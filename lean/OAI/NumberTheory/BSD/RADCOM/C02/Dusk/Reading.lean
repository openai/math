module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Symbol

/-! # Payment and joint transport for readings -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk
open OAI.NumberTheory.RankCircuits Chip Bose Filter Topology MeasureTheory Momentum Spectrum Virtual
open Real (exp)
open scoped Classical RealInnerProductSpace

variable {S : Scene} {p : Nat.Primes} {A : Type}
  [CommRing A] [Algebra (Cp p) A]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {u : Store S p A}
variable {r : S.Site} {T : Scene}

variable {F : Frame S} {x : F.M}


namespace Sat
variable (s : Sat u)

abbrev Bills := ∀ i, Asset S p (s.v i).B

/-- Approximate payment in saturation samples. -/
def Spends (X : s.Bills) (c : ℝ) :=
  ∀ b, c < b → ∀ᶠ i in s.lim, (s.v i).r + X i ≤ (s.v i).r + cash b

namespace Spends

variable {s} {X Y : s.Bills} {c d : ℝ}

lemma le (h : s.Spends X c)
    (hXY : ∀ᶠ i in s.lim, (s.v i).r + Y i ≤ (s.v i).r + X i) :
    s.Spends Y c :=
  fun b hb => (hXY.and (h b hb)).mono fun _ h => h.1.trans h.2

lemma weaken (h : s.Spends X c) (hXY : ∀ᶠ i in s.lim, Y i ≤ X i) :
    s.Spends Y c :=
  h.le (hXY.mono fun _ h => add_le_add_right h _)

lemma mono (h : s.Spends X c) (hle : c ≤ d) : s.Spends X d :=
  fun b hb => h b (hle.trans_lt hb)

lemma of_bound (h : ∀ᶠ i in s.lim, (s.v i).r + X i ≤ (s.v i).r + cash c) :
    s.Spends X c :=
  fun _ hb => h.mono fun _ hi => hi.trans (add_le_add_right (cash_le_cash hb.le) _)

lemma free (h : ∀ᶠ i in s.lim, Free (X i) (s.v i).r) : s.Spends X 0 :=
  of_bound (by simpa [Free] using h)


lemma zero : s.Spends (fun _ => 0) 0 :=
  free (.of_forall fun _ => free_zero _)

lemma close (h : ∀ b, c < b → s.Spends X b) : s.Spends X c :=
  fun d hd => let ⟨_,h₁,h₂⟩ := exists_between hd; h _ h₁ d h₂

lemma limit {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → ℝ}
    (hf : Tendsto f l (𝓝 c)) (h : ∀ᶠ i in l, s.Spends X (f i)) :
    s.Spends X c :=
  close fun _ hb => let ⟨_,hx,hb⟩ := (h.and (hf.eventually (gt_mem_nhds hb))).exists
                    hx.mono hb.le

lemma add (h : s.Spends X c) (g : s.Spends Y d) :
    s.Spends (fun i => X i + Y i) (c+d) := by
  intro b hb
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_sub_iff_add_lt.mpr hb)
  filter_upwards [h a ha, g (b-a) (by linarith)] with i hi gi
  rw [← add_assoc]
  apply (add_le_add_left hi _).trans
  rw [add_right_comm]
  apply (add_le_add_left gi _).trans
  rw [add_assoc, ← map_add, sub_add_cancel]


lemma sum {ι : Type*} {L : Finset ι} {X : ι → s.Bills} {c : ι → ℝ}
    (h : ∀ j ∈ L, s.Spends (X j) (c j)) :
    s.Spends (fun i => ∑ j ∈ L, X j i) (∑ j ∈ L, c j) := by
  induction L using Finset.induction with
  | empty => simpa using zero
  | @insert j L hj ih =>
    rw [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert hj]
    exact h.1.add (ih h.2)

lemma descend {x : Asset S p u.B} (h : s.Spends (fun i => issue (s.push i) x) c) :
    u.r + x ≤ u.r + cash c :=
  s.pay h

lemma root {x : Asset S p A} (h : s.Spends (fun i => issue (s.v i).val x) c) :
    u.r + issue u.val x ≤ u.r + cash c :=
  descend (s:=s) (by simpa only [issue_issue, (s.path _).extd.val])

end Spends


/-- Family of tap payments on sat signal. -/
def taps (l : Line S.Site) (z : s.R) : s.Bills :=
  fun i => tap p l (s.get i z)

variable {s}

lemma Tapped.spends {l z} (h : s.Tapped l z) : s.Spends (s.taps l z) 0 :=
  Spends.free h

lemma Spends.tapAdd {l z w c d}
    (h : s.Spends (s.taps l z) c) (g : s.Spends (s.taps l w) d) :
    s.Spends (s.taps l (z+w)) (c+d) :=
  (h.add g).weaken (.of_forall fun i => by simp only [taps,map_add]; exact tap_add ..)


lemma Guards.spends [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {c : E → S.Site} {U : Set E} {o z : E} {a b d : ℝ} {t y}
    (g : s.Guards c t y) (hc : IsChart c) (plan : Plan U t) (away : 0 ∉ U)
    (src : s.Eval (c o) y) (dst : s.Eval (c z) y)
    (ha : ‖s.den (c o) y‖ ≤ exp (-a))
    (hd : 0 ≤ d) (dom : ∀ q ∈ U, b + ⟪z-o,q⟫ ≤ a+d) :
    s.Spends (s.taps (flat (c z) b) y) ((Λ E).real U * d) := by
  refine Spends.limit ((tendsto_id'.mpr (nhdsWithin_le_nhds (s:=Set.Ioi d))).const_mul _) ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  change d < e at he
  have h := src.tap (ha.trans_lt (Real.exp_lt_exp.mpr
    (show -a < -(a+d-e) by linarith)))
  obtain ⟨k,hk⟩ := dst
  refine Spends.of_bound ?_
  filter_upwards [g.sample, h, hk] with i gi hi ki
  exact gi.pay hc plan hi ⟨_,ki⟩ (hd.trans he.le)
    (by rwa [id_eq,sub_add_cancel]) (by simp [away])


namespace Reads

variable (v : View F x r)

/-- Read a projected value, given dense evaluation equation. -/
lemma proj {z a z'} {U} (hU : IsCell U)
    (h : s.Reads v.place z a)
    (e : s.Eval r z')
    (g : s.proj (direct F x v.here) U (s.den r z) = s.den r z') :
    s.Reads v.place z' ((v.model s).act.e v.base U a) := by
  refine ⟨e,?_⟩
  rw [← g, ← h.eq]
  exact (v.project_dense s hU _).symm


variable {y : F.M} {r' : S.Site} (w : View F y r')

/-- Jointly read projections by one guarded signal. -/
lemma joint {U t} (plan : Plan U t) {z a b}
    (h : s.Reads v.place z a) (g : s.Reads w.place z b) :
    ∃ z', s.Guards F.site t z' ∧
      s.Reads v.place z' ((v.model s).act.e v.base U a) ∧
      s.Reads w.place z' ((w.model s).act.e w.base U b) := by
  obtain ⟨_,k,⟨e,p⟩,e',p'⟩ := Sat.joint (direct F x v.here) (direct F y w.here)
    rfl plan h.eval g.eval
  exact ⟨_,k,h.proj v plan.cell e p,g.proj w plan.cell e' p'⟩


lemma transport {U} (hU : IsCell U) {z a b}
    (h : s.Reads v.place z a) (g : s.Reads w.place z b)
    {d : ℝ} (dom : ∀ q ∈ U, ⟪y-x,q⟫ ≤ d) :
    ‖(w.model s).act.e w.base U b‖ ≤ exp d * ‖(v.model s).act.e v.base U a‖ := by
  obtain ⟨_,plan⟩ := exists_plan hU
  obtain ⟨_,k,h,g⟩ := h.joint v w plan g
  have ex := v.here
  have ey := w.here
  subst r r'
  rw [← h.norm, ← g.norm]
  exact k.transport (frame_isChart F) plan h.eval g.eval dom


/-- Tap payment for value with away support. -/
lemma spends {U} (hU : Away U) {z a} (h : s.Reads v.place z a)
    (supp : (v.model s).act.e v.base U a = a)
    {b d : ℝ} (hd : 0 ≤ d) (ha : ‖a‖ ≤ exp (-(b-d))) :
    s.Spends (s.taps (flat (F.site x) b) z) ((Λ _).real U * d) := by
  have ex := v.here
  subst r
  obtain ⟨_,plan⟩ := exists_plan hU.cell
  obtain ⟨q,k,g,_⟩ := h.joint v v plan h
  rw [supp] at g
  rw [← g.norm] at ha
  have hz := (h.sub g).tap (d:=b) (by simp [Real.exp_pos])
  simpa only [sub_add_cancel, zero_add] using hz.spends.tapAdd
    (k.spends (frame_isChart F) plan hU.not_zero g.eval g.eval ha hd (by simp))


end Reads

variable {r' : S.Site} {T' : Scene}

variable (s) in
/-- Two values read by one signal. -/
def Joint (q : Place r T) (q' : Place r' T')
    (a : (s.model q).A) (a' : (s.model q').A) :=
  ∃ z, s.Reads q z a ∧ s.Reads q' z a'

namespace Joint

variable {q : Place r T} {q' : Place r' T'}
  {a b : (s.model q).A} {a' b' : (s.model q').A}

lemma zero : s.Joint q q' 0 0 := ⟨_, s.reads_zero _, s.reads_zero _⟩
lemma one : s.Joint q q' 1 1 := ⟨_, s.reads_one _, s.reads_one _⟩

lemma scalar (c : Cp p) : s.Joint q q'
    (algebraMap (Cp p) _ c) (algebraMap (Cp p) _ c) :=
  ⟨_, s.reads_scalar _ c, s.reads_scalar _ c⟩

lemma smul (h : s.Joint q q' a a') (c : Cp p) :
    s.Joint q q' (c • a) (c • a') :=
  let ⟨_,h,g⟩ := h; ⟨_,h.smul _,g.smul _⟩

lemma pow (h : s.Joint q q' a a') (n : ℕ) :
    s.Joint q q' (a^n) (a'^n) :=
  let ⟨_,h,g⟩ := h; ⟨_,h.pow _,g.pow _⟩


lemma add (h : s.Joint q q' a a') (g : s.Joint q q' b b') :
    s.Joint q q' (a+b) (a'+b') :=
  let ⟨_,h,h'⟩ := h; let ⟨_,g,g'⟩ := g; ⟨_,h.add g,h'.add g'⟩

lemma sub (h : s.Joint q q' a a') (g : s.Joint q q' b b') :
    s.Joint q q' (a-b) (a'-b') :=
  let ⟨_,h,h'⟩ := h; let ⟨_,g,g'⟩ := g; ⟨_,h.sub g,h'.sub g'⟩

lemma mul (h : s.Joint q q' a a') (g : s.Joint q q' b b') :
    s.Joint q q' (a*b) (a'*b') :=
  let ⟨_,h,h'⟩ := h; let ⟨_,g,g'⟩ := g; ⟨_,h.mul g,h'.mul g'⟩

variable {y : F.M} (v : View F x r) (w : View F y r')
variable {U : Set F.M} {a : (v.model s).A} {b : (w.model s).A}

lemma proj (hU : IsCell U)
    (h : s.Joint v.place w.place a b) :
    s.Joint v.place w.place ((v.model s).act.e v.base U a) ((w.model s).act.e w.base U b) := by
  obtain ⟨_,plan⟩ := exists_plan hU
  obtain ⟨_,h,g⟩ := h
  obtain ⟨_,_,h⟩ := h.joint v w plan g
  exact ⟨_,h⟩

lemma transport (hU : IsCell U)
    (h : s.Joint v.place w.place a b)
    {d : ℝ} (dom : ∀ q ∈ U, ⟪y-x,q⟫ ≤ d) :
    ‖(w.model s).act.e w.base U b‖ ≤ exp d * ‖(v.model s).act.e v.base U a‖ :=
  let ⟨_,h,g⟩ := h; h.transport v w hU g dom


lemma move (hU : IsCell U)
    (h : s.Joint v.place w.place a b)
    (supp : (w.model s).act.e w.base U b = b)
    {c d : ℝ} (ha : ‖a‖ ≤ exp (-c))
    (dom : ∀ q ∈ U, d + ⟪y-x,q⟫ ≤ c) :
    ‖b‖ ≤ exp (-d) := by
  have g := h.transport v w hU (d:=c-d) (fun q hq => by linarith [dom q hq])
  rw [supp] at g
  apply g.trans
  rw [show -d = c-d + -c by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_left
    (((v.model s).contraction v.base hU a).trans ha) (Real.exp_pos _).le
