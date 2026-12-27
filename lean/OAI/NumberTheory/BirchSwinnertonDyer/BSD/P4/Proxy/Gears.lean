module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Dial

/-!
# Ribbons — Long operator and covariance

Using triple products of masks, with a path label as coefficient.
The path covariance turns into the required wire/slot congruence.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
namespace BSD.P4.Proxy
open P2 P3 Columns Hol _root_.CategoryTheory CategoryTheory
open scoped _root_.Matrix

open SharedCat Preadditive

section residue

variable {A B C : Coeff} {i : A ⟶ B} {j : B ⟶ C}
  (s : Matrix.Splitting i.matrix j.matrix) (p : Nat.Primes) (e : ℕ) (x : PlaceOver arch)

lemma natural (i : A ⟶ B) :
    residue B p e x * i.matrix.castInt _ = i.matrix.castInt _ * residue A p e x := by
  let g := PadicInt.toZModPow (p := p.val) e
  have h := congrArg (Matrix.map · g) (i.isEquivariant p (ArchSector.toPlace.symm x).gal)
  have hi : (i.matrix.castInt _).map g = i.matrix.castInt _ := by ext; simp
  rw [Matrix.map_mul,Matrix.map_mul,hi] at h
  exact h

lemma blockRow :
    s.r.castInt _ * residue B p e x =
      residue A p e x * s.r.castInt _ + offDiag s p e x * j.matrix.castInt _ := by
  conv_lhs =>
    rw [← Matrix.mul_one (s.r.castInt _ * _), ← Matrix.castInt_one, ← s.id,
      Matrix.castInt_add,Matrix.castInt_mul,Matrix.castInt_mul]
  rw [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (i.matrix.castInt _),
    natural, ← Matrix.mul_assoc, ← Matrix.castInt_mul, s.ri, Matrix.castInt_one, Matrix.one_mul,
    ← Matrix.mul_assoc _ _ (j.matrix.castInt _)]


lemma castMV {m n : Type*} [Fintype n] (M : Matrix m n ℤ) (v : n → ℤ) (S : Type*) [Ring S] :
    (fun a => ((M *ᵥ v) a : S)) = M.castInt S *ᵥ (fun b => v b) :=
  funext ((Int.castRingHom S).map_mulVec M v)

lemma affine_label (lam lab : B.ι → ℤ) {c : C.ι}
    (h : j.matrix *ᵥ lam = Pi.single c 1)
    (hg : (fun u => (lab u : ZMod (p.val ^ e))) =
      residue B p e x *ᵥ (fun u => lam u)) (a : A.ι) :
    ((s.r *ᵥ lab) a : ZMod (p.val ^ e)) =
      (∑ b, residue A p e x a b * ((s.r *ᵥ lam) b : ZMod (p.val ^ e))) + offDiag s p e x a c := by
  have L := castMV s.r lab (ZMod (p.val ^ e))
  rw [hg, Matrix.mulVec_mulVec, blockRow, Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← castMV, ← castMV,h] at L
  refine (congrFun L a).trans (congrArg (Add.add _) ?_)
  unfold Matrix.mulVec dotProduct
  simp [Pi.single_apply]

end residue


lemma div_local {ι : Type*} (m : ℕ) {F G : ι → Local arch ℤ}
    (h : ∀ i x, (F i x : ZMod m) = G i x) :
    ∃ H, F = G + m • H := by
  refine ⟨fun i => (F i - G i).map (· / m), ?_⟩
  funext i
  refine LocallyConstant.ext fun x => ?_
  have d : (m : ℤ) ∣ F i x - G i x :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by rw [Int.cast_sub,h,sub_self])
  rw [Pi.add_apply, Pi.smul_apply, LocallyConstant.add_apply, LocallyConstant.smul_apply]
  change _ = G i x + m • ((F i x - G i x) / m)
  rw [nsmul_eq_mul, Int.mul_ediv_cancel' d]
  abel

lemma local_sum_apply {α : Type*} [Ring α] {ι : Type*}
    (f : ι → Local arch α) (s : Finset ι) (x) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (LocallyConstant.evalRingHom x) f s

namespace Ink
variable {R : Realization} [R.World] {A B C : Coeff} {i : A ⟶ B} {j : B ⟶ C}
  {s : Matrix.Splitting i.matrix j.matrix} {M : Log.Shape} {H : ℕ} {q : Query}
  {c : C.ι} (t : Ink R s M H q c)

abbrev Triple := Σ σ, t.L.E σ × t.L.J

def back (a : A.ι) (g : t.Triple) : ℤ :=
  (s.r *ᵥ (t.U.panel g.1).lam g.2.1 g.2.2) a

def fore (a : A.ι) (g : t.Triple) : Local arch ℤ :=
  (t.view g.1).map fun v => (s.r *ᵥ v.label g.2.1 g.2.2) a


def triple (g : t.Triple) : Op (R.sWire q.x) :=
  t.player.b g.2.2 * t.player.a g.1 g.2.1.val * t.player.c g.1

lemma triple_admits (g : t.Triple) : (t.triple g).Admits t.price :=
  (((t.player.b_admits _).mul (t.player.a_admits _ _)).mul (t.player.c_admits _)).mono t.fee_triple

lemma sum_triple : ∑ g : t.Triple, t.triple g = 1 := by
  simp only [Triple,Fintype.sum_sigma,Fintype.sum_prod_type,triple]
  exact t.player.sum_b_a_c

def ribbon (f : t.Triple → Local arch ℤ) :=
  ∑ g, scalar (R.sWire q.x) (f g) * fixed arch (t.triple g)

lemma ribbon_at (f) (x) : t.ribbon f x = ∑ g, f g x • t.triple g := by
  rw [ribbon, local_sum_apply]
  exact Finset.sum_congr rfl fun g _ => scalar_mul ..

lemma term_paid (f g) : Paid t.price (scalar (R.sWire q.x) f * fixed arch (t.triple g)) := by
  simpa using (Paid.scalar f).mul (Paid.fixed _ (t.triple_admits g))

lemma ribbon_paid (f) : Paid t.price (t.ribbon f) := .sum fun _ _ => t.term_paid _ _

abbrev long (a : A.ι) := t.ribbon (t.fore a)


def project : (t.Triple → Local arch ℤ) →+ (q.W R ⟶ q.L R) where
  toFun f := ∑ g, t.press (t.triple g) ≫ q.read R ≫ q.emit R (f g)
  map_zero' := by simp [Query.emit]
  map_add' f g := by simp [Query.emit, comp_add, Finset.sum_add_distrib]

lemma project_def (f) :
    t.project f = ∑ g, t.press (t.triple g) ≫ q.read R ≫ q.emit R (f g) := rfl

lemma project_scalar (f : Local arch ℤ) :
    t.project (fun _ => f) = q.read R ≫ q.emit R f := by
  rw [project_def, ← sum_comp, t.press_sum _ t.triple_admits t.sum_triple, Category.id_comp]

def reference (v : t.Triple → ℤ) : q.W R ⟶ q.W R :=
  ∑ g, v g • t.press (t.triple g)

lemma project_mul (f : Local arch ℤ) (v : t.Triple → ℤ) :
    t.project (fun g => v g • f) = t.reference v ≫ q.read R ≫ q.emit R f := by
  simp only [project_def, Query.emit, map_zsmul, comp_zsmul,
    reference, sum_comp, zsmul_comp]


/-- On lowering we recover the action by masks, now in the slot. -/
lemma inc_project (f) :
    t.inc ≫ t.project f = t.lower ≫ t.T.transport q.S (t.ribbon f) := by
  rw [project_def, ribbon,
    Pane.transport_sum (R.binary_sWire _) t.move.sub
      (fun _ _ => (t.term_paid _ _).allows t.move), comp_sum, comp_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h := t.triple_admits g
  rw [← transport_emit (R.binary_sWire _) ((Paid.fixed _ h).allows t.move),
    ← Category.assoc t.lower, t.read_press _ h, Category.assoc, Category.assoc]


def answer : Answer R s q c where
  F a := t.project (t.fore a)
  z b := t.reference (t.back b)
  square p e hd a σ τ hσ hτ := by
    let V : t.Triple → Local arch ℤ :=
      (∑ b, fun g => t.back b g • σ b) + fun _ => τ
    have eq (g : t.Triple) (x) :
        (t.fore a g x : ZMod (p.val ^ e)) = V g x := by
      simp only [V, Pi.add_apply, LocallyConstant.add_apply, Finset.sum_apply,
        local_sum_apply, LocallyConstant.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_sum,
        Int.cast_mul, hσ, hτ, mul_comm _ (residue A p e x _ _)]
      exact affine_label s p e x _ _ (t.lam _ _ _)
        ((t.matches_view _ _).gal _ _ _ _ (hd.trans t.dvd)) a
    obtain ⟨h, hh⟩ := div_local _ eq
    refine ⟨t.project h, ?_⟩
    rw [hh, map_add, map_nsmul]
    unfold V
    simp only [map_add, map_sum, project_mul, project_scalar, add_sub_cancel_left]

end BSD.P4.Proxy.Ink

end

/-!
# Gears — Short operator

We can afford the short entry/exit masks only. Compare to the long
operator by factoring their difference through differences of deck
masks on the A and B tables.
-/

@[expose] public noncomputable section
namespace BSD.P4.Proxy
open P2 P3 Columns Hol _root_.CategoryTheory CategoryTheory
open scoped _root_.Matrix

namespace Ink
variable {R : Realization} [R.World] {A B C : Coeff} {i : A ⟶ B} {j : B ⟶ C}
  {s : Matrix.Splitting i.matrix j.matrix} {M : Log.Shape} {H : ℕ} {q : Query}
  {c : C.ι} (t : Ink R s M H q c)


section

variable (σ : Bool)

def mixA : (t.L.I σ → ℤ) →+* Op (R.sWire q.x) where
  toFun f := ∑ r, f r • t.player.a σ r
  map_zero' := by simp
  map_one' := by simp [t.player.sum_a]
  map_add' := by simp [add_smul, Finset.sum_add_distrib]
  map_mul' f g := by
    rw [Finset.sum_mul]
    simp only [Pi.mul_apply, mul_smul, smul_mul_assoc, t.player.a_mul_weight]

def mixB : (t.L.J → ℤ) →+* Op (R.sWire q.x) where
  toFun f := ∑ r, f r • t.player.b r
  map_zero' := by simp
  map_one' := by simp [t.player.sum_b]
  map_add' := by simp [add_smul, Finset.sum_add_distrib]
  map_mul' f g := by
    rw [Finset.sum_mul]
    simp only [Pi.mul_apply, mul_smul, smul_mul_assoc, t.player.b_mul_weight]


lemma pair (f : t.L.J → ℤ) (g : t.L.I σ → ℤ) :
    t.mixB f * t.mixA σ g * t.player.c σ =
      ∑ r : t.L.E σ, ∑ j, (f j * g r.val) • t.triple ⟨σ,r,j⟩ := by
  let term r j := (f j * g r) • (t.player.b j * t.player.a σ r * t.player.c σ)
  change (∑ j, f j • t.player.b j) * (∑ r, g r • t.player.a σ r) * _ = _
  rw [Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ r, ∑ j, term r j := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul,Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by
        rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc,smul_mul_assoc,← mul_smul]
    _ = _ := by
      symm
      refine Fintype.sum_of_injective (fun r : t.L.E σ => r.val) Subtype.val_injective _ _
        (fun r hr => ?_) (fun _ => rfl)
      have ne : r ∉ t.L.eligible σ := fun h => hr ⟨⟨r,h⟩,rfl⟩
      simp [term,mul_assoc,t.player.a_mul_c_zero ne]

def maskA (g : t.FaceType σ → t.L.I σ → ℤ) : Tone (R.sWire q.x) arch :=
  (t.view σ).map fun v => t.mixA σ (g v)

def maskB (g : t.FaceType σ → t.L.J → ℤ) : Tone (R.sWire q.x) arch :=
  (t.view σ).map fun v => t.mixB (g v)

lemma maskA_paid (g) : Paid t.fee (t.maskA σ g) :=
  fun _ => (SharedCat.Motion.Admits.sum fun r _ => (t.player.a_admits σ r).zsmul _).atFee _


lemma maskB_paid (g) : Paid t.fee (t.maskB σ g) :=
  fun _ => (SharedCat.Motion.Admits.sum fun r _ => (t.player.b_admits r).zsmul _).atFee _

def start := fixed arch (t.player.c σ)
lemma start_paid : Paid t.fee (t.start σ) := .fixed _ (t.player.c_admits _)

open Classical in
def init (v : t.FaceType σ) (r : t.L.I σ) : M → ℤ :=
  if h : r ∈ t.L.eligible σ then v.init ⟨r,h⟩ else 0

def last (v : t.FaceType σ) (j : t.L.J) :=
  s.r * v.final j

def far (v : t.FaceType σ) (r : t.L.I σ) :=
  v.toLong (v.tagA r) *ᵥ t.init σ v r

def enter (k) := t.maskA σ (fun v r => t.init σ v r k)
def leave (a k) := t.maskB σ (fun v j => t.last σ v j a k)
def turn (k) := t.maskA σ (fun v r => t.far σ v r k)
def mirrorA (k l) := t.maskA σ (fun v r => v.toShort (v.tagA r) k l)
def mirrorB (k l) := t.maskB σ (fun v j => v.toShort (v.tagB j) k l)
def drift (k l) := t.mirrorA σ k l - t.mirrorB σ k l

lemma enter_paid (k) : Paid t.fee (t.enter σ k) := t.maskA_paid _ _
lemma leave_paid (a k) : Paid t.fee (t.leave σ a k) := t.maskB_paid _ _
lemma turn_paid (k) : Paid t.fee (t.turn σ k) := t.maskA_paid _ _


lemma restore (k) : ∑ l, t.mirrorA σ k l * t.turn σ l = t.enter σ k := by
  refine LocallyConstant.ext fun x => ?_
  rw [local_sum_apply]
  let v := t.view σ x
  change ∑ l, t.mixA σ (fun r => v.toShort (v.tagA r) k l) *
    t.mixA σ (fun r => t.far σ v r l) = t.mixA σ (fun r => t.init σ v r k)
  simp only [← map_mul, ← map_sum]
  refine congrArg _ (funext fun r => ?_)
  rw [Finset.sum_apply]
  change (v.toShort (v.tagA r) *ᵥ t.far σ v r) k = _
  have u : v.toShort (v.tagA r) * v.toLong (v.tagA r) = 1 := (t.matches_view _ _).undo _
  rw [far,Matrix.mulVec_mulVec,u,Matrix.one_mulVec]

omit [R.World] in
lemma fore_at (r : t.L.E σ) (j) (a : A.ι) (x) :
    t.fore a ⟨σ,r,j⟩ x =
      ∑ k, ∑ l,
        let v := t.view σ x
        t.last σ v j a k * v.toShort (v.tagB j) k l * t.far σ v r.val l := by
  let v := t.view σ x
  have h : v.label r j = v.final j *ᵥ
      (v.toShort (v.tagB j) *ᵥ t.far σ v r.val) := by
    have e : t.init σ v r.val = v.init r := by simp [init,r.property]
    rw [far,e, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact (t.matches_view _ _).factor _ _

  change (s.r *ᵥ v.label r j) a = _
  rw [h,Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,last,mul_assoc]
  rfl

lemma leave_term (a k l x) :
    (t.leave σ a k * t.mirrorB σ k l * t.turn σ l * t.start σ) x =
      ∑ r : t.L.E σ, ∑ j,
        let v := t.view σ x
        (t.last σ v j a k * v.toShort (v.tagB j) k l * t.far σ v r.val l) • t.triple ⟨σ,r,j⟩ := by
  let v := t.view σ x
  change t.mixB (fun j => t.last σ v j a k) * t.mixB (fun j => v.toShort (v.tagB j) k l) *
    t.mixA σ (fun r => t.far σ v r l) * t.player.c σ = _
  rw [← map_mul]
  exact t.pair ..

end

lemma swap_four {I J K L Z : Type*} [AddCommMonoid Z]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L] (f : I → J → K → L → Z) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (a : I × J) (b : K × L) => f a.1 a.2 b.1 b.2))


lemma long_eq (a : A.ι) :
    t.long a = ∑ σ, ∑ k, ∑ l,
      t.leave σ a k * t.mirrorB σ k l * t.turn σ l * t.start σ := by
  refine LocallyConstant.ext fun x => ?_
  simp only [long,ribbon_at,Triple,Fintype.sum_sigma,Fintype.sum_prod_type,
    fore_at,local_sum_apply,leave_term, Finset.sum_smul]
  exact Finset.sum_congr rfl fun σ _ => swap_four _

def short (a : A.ι) :=
  ∑ σ, ∑ k, t.leave σ a k * t.enter σ k * t.start σ

lemma diff_eq (a : A.ι) :
    t.short a - t.long a = ∑ σ, ∑ k, ∑ l,
      t.leave σ a k * t.drift σ k l * t.turn σ l * t.start σ := by
  simp only [drift,short,long_eq,← restore, Finset.mul_sum, Finset.sum_mul, ← mul_assoc,
    mul_sub,sub_mul,Finset.sum_sub_distrib]

lemma short_paid (a) : Paid t.price (t.short a) :=
  .sum fun _ _ => .sum fun _ _ =>
    (((t.leave_paid _ _ _).mul (t.enter_paid _ _)).mul (t.start_paid _)).mono t.fee_triple


section bounds
omit [R.World]

variable (σ : Bool) (x : PlaceOver arch)

lemma init_bound (r k) : |(t.init σ (t.view σ x) r k : ℝ)| ≤ D t.n ^ H := by
  unfold init
  split
  · exact (t.matches_view σ x).short_init _ _
  · simp only [Pi.zero_apply,Int.cast_zero,abs_zero]
    exact pow_nonneg (D_pos _).le _

def factor (s : Matrix.Splitting i.matrix j.matrix) : ℝ :=
  ∑ a, ∑ b, |(s.r a b : ℝ)|

lemma last_bound (j a k) :
    |(t.last σ (t.view σ x) j a k : ℝ)| ≤ factor s * D t.n ^ H := by
  rw [last, Matrix.mul_apply, Int.cast_sum]
  have h : ∑ b, |(s.r a b : ℝ)| ≤ factor s :=
    Finset.single_le_sum (f := fun a => ∑ b, |(s.r a b : ℝ)|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  refine (Finset.abs_sum_le_sum_abs ..).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right h (pow_nonneg (D_pos _).le _)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Int.cast_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left ((t.matches_view σ x).short_final _ _ _) (abs_nonneg _)

lemma mirror_bound (u k l) :
    |(t.view σ x).toShort u k l| ≤ ((t.m : ℕ) : ℤ) ^ H := by
  exact_mod_cast (t.matches_view σ x).deck_short u k l

end bounds

end BSD.P4.Proxy.Ink

end
end OAI.NumberTheory.BirchSwinnertonDyer
