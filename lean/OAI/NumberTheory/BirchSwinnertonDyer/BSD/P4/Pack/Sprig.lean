module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.Fair

/-!
# Building the packed projector

Use a color for each trial whose matching cut dominates that trial's
local corner. This lets us assemble all projectives. Combined with the
scalar packing (on the success color), this yields a full kit.
-/

noncomputable section

/-!
## Project onto packed image
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Pack
open Log _root_.CategoryTheory CategoryTheory

variable {R : Type*} [Ring R]

/-- Maps for a tentative patch, before packing the global idempotent. -/
structure Sprig (d : R) (x : Raw R) (k : Log.Shape) (e : k → R) where
  a : Matrix k x.shape R
  b : Matrix x.shape k R
  right : a * x.proj = a
  left : x.proj * b = b
  loc : Slides d x.proj d
  sa : Slide e a (fun _ => d)
  sb : Slide (fun _ => d) b e
  source : rs (fun _ => d) (b * a) = rs (fun _ => d) x.proj

namespace Sprig

section
variable {d : R} {x : Raw R} {k : Log.Shape} {e} (s : Sprig d x k e)

abbrev image := s.a * s.b

lemma slide : Slide e s.image e := s.sa.mul s.sb

lemma image_a : rs e (s.image * s.a) = rs e s.a := by
  rw [image,Matrix.mul_assoc,s.sa.through,s.source,← s.sa.through,s.right]

lemma idem : rs e (s.image * s.image) = rs e s.image := by
  change rs e (s.image * (s.a * s.b)) = _
  rw [← Matrix.mul_assoc, ← rs_mul, s.image_a, rs_mul]
end

variable {W : Window R} {x : ℕ → Raw R} {k : Log.Shape}
  {t : k → Tint} (s : ∀ n, Sprig (W.d n) (x n) k (W.e t n))

abbrev images := fun n => (s n).image

variable (sep : W.Separates) (P : Matrix k k R) (hp : W.Mat t t (images s) P)

include sep hp
lemma idem_p : P * P = P :=
  hp.eq_of_same sep ((hp.mul hp).congr_cut
    fun n => (s n).idem) |>.symm

@[instance_reducible]
def patch : Patch W x (Raw.mk k P (idem_p s sep P hp)) where
  tint := t
  enc n := Raw.hom (P * (s n).a)
    (by rw [Matrix.mul_assoc,(s n).right])
    (by change P * (P * (s n).a) = _; rw [← Matrix.mul_assoc,idem_p s sep P hp])
  dec n := Raw.hom ((s n).b * P)
    (by change (s n).b * P * P = _; rw [Matrix.mul_assoc,idem_p s sep P hp])
    (by rw [← Matrix.mul_assoc,(s n).left])
  loc n := (s n).loc
  glob := hp.slide
  enc_slide n := (hp.slide n).mul (s n).sa
  dec_slide n := (s n).sb.mul (hp.slide n)
  enc_dec n := by
    change rs (W.e t n) ((P * (s n).a) * ((s n).b * P)) = rs (W.e t n) P
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (s n).a, (hp.slide n).through,← rs_mul]
    rw [show (s n).a * (s n).b = images s n from rfl, ← hp.piece, rs_mul,
      ← (hp.slide n).through,idem_p s sep P hp,idem_p s sep P hp]
  dec_enc n := by
    change rs (W.loc n) (((s n).b * P) * (P * (s n).a)) = _
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, idem_p s sep P hp, (s n).sb.through,
      ← rs_mul, hp.piece, rs_mul]
    rw [(s n).image_a,← (s n).sb.through,(s n).source]

end Sprig

variable {C : Context} {W : Pool C → Window R} {L : Plot R} {M : Support ℝ R}
    {x : Pool C → ℕ → Raw R} {k : Log.Shape}

private def Armed.ofSprig (h : Armed L M W)
    (hx : TrialObj L M x) (t : k → Tint)
    (s : ∀ j : Pool C × ℕ, Sprig ((W j.1).d j.2) (x j.1 j.2) k ((W j.1).e t j.2))
    (ha : Flow L (fun j => M j.1.supp) (fun j => (s j).a))
    (hb : Flow L (fun j => M j.1.supp) (fun j => (s j).b)) :
    BlockData L M W x := by
  let imgs i := Sprig.images (W := W i) (fun n => s (i,n))
  let P i := (W i).packMat t (imgs i)
  have H := h.builds.assemble_mat 0 imgs (ha.mul hb).good
    (fun _ => t) (fun _ => t) (fun i n => (s (i,n)).slide)
  have flow : Flow L (fun i => M i.supp) P := ⟨H.1, fun i a b =>
    h.closed i _ subset_rfl _ (h.e i _) ((H.2 i).entry a b)
      (fun n => (ha.mul hb).mem (i,n) a b)⟩
  refine ⟨_, fun i => Sprig.patch _ (h.sep i) (P i) (H.2 i),
    hx, ⟨flow.mem,flow.good⟩, ?_,?_⟩
  · have := (flow.comp Prod.fst).mul ha
    exact ⟨this.mem,this.good⟩
  · have := hb.mul (flow.comp Prod.fst)
    exact ⟨this.mem,this.good⟩

end BSD.P4.Pack
namespace BSD.P4.Pack
open Log _root_.CategoryTheory CategoryTheory

variable {R : Type*} [Ring R]

variable {m n : Log.Shape} {d e : R}

private def pad (R : Type*) [Ring R] (f : m ↪ n) : Matrix n m R :=
  Matrix.of fun j i => if f i = j then 1 else 0

private def trim (R : Type*) [Ring R] (f : m ↪ n) : Matrix m n R :=
  (pad R f).transpose

private lemma split (f : m ↪ n) : trim R f * pad R f = 1 := by
  ext
  simp [Matrix.mul_apply,trim,pad,Matrix.one_apply,eq_comm]

private lemma bit (f : m ↪ n) (j i) : pad R f j i = 0 ∨ pad R f j i = 1 := by
  by_cases h : f i = j <;> simp [pad,h]

private def diag (n : Log.Shape) (d : R) : Matrix n n R :=
  d • 1

private lemma diag_slide {x} (h : e*x = x*d) : Slides e (diag n x) d := by
  intro i j; by_cases he : i = j <;> simp [diag,he,h]

private lemma pad_slide {e : n → R} (f : m ↪ n) (q : R) (he : ∀ i, e (f i) = q) :
    Slide e (pad R f) (fun _ => q) := by
  intro i j; by_cases h : f j = i
  · subst i; simp [pad,he]
  · simp [pad,h]

private lemma trim_slide {e : n → R} (f : m ↪ n) (q : R) (he : ∀ i, e (f i) = q) :
    Slide (fun _ => q) (trim R f) e := by
  intro i j; by_cases h : f i = j
  · subst j; simp [trim,pad,he]
  · simp [trim,pad,h]

private def place {x : Raw R} {e : n → R} (f : x.shape ↪ n)
    (q y : R) (he : ∀ i, e (f i) = q)
    (comm : Commute q y) (hy : y * y = y)
    (h : Slides (q*y) x.proj (q*y)) :
    Sprig (q*y) x n e where
  a := (pad R f * diag _ y) * x.proj
  b := x.proj * (diag _ y * trim R f)
  right := by rw [Matrix.mul_assoc,x.proj_idem]
  left := by rw [← Matrix.mul_assoc,x.proj_idem]
  loc := h
  sa := ((pad_slide f q he).mul (diag_slide (by
    rw [← mul_assoc, ← comm.eq, mul_assoc, hy]))).mul h
  sb := h.mul ((diag_slide (by rw [mul_assoc, hy, comm.eq])).mul (trim_slide f q he))
  source := by
    have diag_ret : (q*y) • (diag x.shape y * diag _ y) =
        (q*y) • (1 : Matrix x.shape x.shape R) := by
      rw [diag,Matrix.smul_mul,Matrix.one_mul,smul_smul y y,hy,smul_smul,mul_assoc q y y,hy]
    have scale (M : Matrix x.shape x.shape R) : rs (fun _ => q*y) M = (q*y) • M := rfl
    rw [scale,scale]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (trim R f),split,Matrix.one_mul,h.pass,
      ← Matrix.mul_assoc (diag _ _),← Matrix.smul_mul,diag_ret,
      Matrix.smul_mul,Matrix.one_mul,← h.pass,x.proj_idem]

private def addHue {a b : Type} {d : ℕ} (c : Fin d) (f : a ↪ b) : a ↪ Fin d × b :=
  ⟨fun i => (c,f i), fun _ _ h => f.injective (congrArg Prod.snd h)⟩

namespace Fair.Sieve
variable {C : Context} {s : Bead.Spec} {w : Fair C s}

public def full (r : Sieve w) {N : ℕ} (hue : ℕ → Fin N)
    (hc : ∀ P n, (r.cut P (some (hue n))).e n = r.q P n) :
    Pool.FullKit C s where
  toKit := r.kit
  creates := ⟨fun x hx => by
    have hm := hx.good.row
    let d := (Bounded.embed hm).choose
    let k : Log.Shape := ⟨Fin N × Fin (d+1)⟩
    let t (i : k) : Tint := some i.1
    let f (j : Pool C × ℕ) : (x j.1 j.2).shape ↪ k :=
      addHue (hue j.2) ((Bounded.embed hm).choose_spec.some j)
    have hk : Bounded (fun _ : Pool C × ℕ => k) := Budget.Fits.const _ _
    have hp := hx.id.flow.enlarge r.armed.readyAll.le

    have hi := (w.area_grid 0 0).enlarge (fun j => (pal C).mono (j.1.sub_supp j.2))
    refine r.armed.ofSprig hx t (fun j =>
      place (n := k) (f j) (r.q j.1 j.2) (w.c j.1 j.2).y
        (fun _ => hc ..) (r.comm _ _ ((w.area_grid 0 0).mem j)) (w.c _ _).y_idem
        (fun _ _ => r.armed.readyAll.d_comm _ _ _ (hx.over j _ _))) ?_ ?_
    · exact ((Flow.bit hk hm (fun j => bit (n := k) (f j))).mul ((Flow.one hm).smul hi)).mul hp
    · have ht : Flow C.R.plot (fun j => pal C j.1.supp) (fun j => trim C.R.A (n := k) (f j)) :=
        Flow.bit hm hk (fun j _ _ => bit (n := k) (f j) _ _)
      exact hp.mul (((Flow.one hm).smul hi).mul ht)⟩

end Fair.Sieve
end BSD.P4.Pack

end OAI.NumberTheory.BirchSwinnertonDyer
