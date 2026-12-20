module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Chart
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Volume

/-!
# Lie Euler calculation

For sufficiently deep lattices, cut each chart's tangent sections
down to the local vector space modulo the lattice. On the overlap
keep just the finite window of Laurent coefficients.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function LaurentSeries

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Depth.Both

open La

variable {p : ℕ} [Fact p.Prime] {d j : ℕ}
    (f : Family (Line.win p)) (b : f.A.TanBasis (Fin d))

def read (j) : V f →+ (Fin d → win j → ZMod p) where
  toFun y i k := (global f b y i).coeff k
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

lemma read_surj (j) : Surjective (read f b j) := by
  intro a
  obtain ⟨y,e⟩ := (global f b).surjective (fun i => framePoly (a i))
  exact ⟨y,funext fun i => funext fun k => by
    change (global f b y i).coeff k = _
    rw [e]; exact frame_coeff ..⟩

lemma read_kernel (v) {x} (h : q f b v j x = 0) :
    read f b j (r f v x) = 0 := by
  funext i k
  change (global f b (r f v x) i).coeff k = 0
  have hk : sgn v * (k : ℤ) < j := by
    cases v
    · simpa [sgn] using k.2.2
    · simpa [sgn] using neg_lt.mp k.2.1
  have := (q_kernel f b v h i).coeff_eq_zero hk
  cases v <;> simpa [coeff_ι,sgn] using this

lemma read_split {y} (h : read f b j y = 0) : ∃ z,
    (∀ i, HasOrder (ι false (global f b (y-z) i)) j) ∧
    (∀ i, HasOrder (ι true (global f b (-z) i)) j) := by
  let x (i) (v : Bool) := if v then 0 else ι v (global f b y i)
  have hh (i) : project j (x i) = 0 := by
    funext k
    simpa [project_apply,x,coeff_ι,sgn,read] using congrFun (congrFun h i) k
  choose g hg using fun i => project_kernel (hh i)
  obtain ⟨z,rfl⟩ := (global f b).surjective g
  exact ⟨z,(fun i => by simpa [x] using hg i false),
    fun i => by simpa [x] using hg i true⟩

lemma read_cut (hj : 0 < j) (deep : ∀ v, f.slack b v ≤ j) :
    Cut (diff (r f false) (r f true))
      ((q f b false j).prodMap (q f b true j)) (read f b j) where
  surj := (q_surj f b false j).prodMap (q_surj f b true j)
  surj' := read_surj f b j
  maps x h := by rw [diff_apply,map_sub,
    read_kernel f b false (x := x.1) (congrArg Prod.fst h),
    read_kernel f b true (x := x.2) (congrArg Prod.snd h),sub_self]
  lifts y h := by
    obtain ⟨z,h0,h1⟩ := read_split f b h
    obtain ⟨x,hx,ex⟩ := kernel_lift f b _ (deep false) _ h0
    obtain ⟨x',hx',ex'⟩ := kernel_lift f b _ (deep true) _ h1
    exact ⟨(x,x'),Prod.ext hx hx', by simp [ex,ex']⟩
  unique x h e := by
    rw [diff_apply,sub_eq_zero] at e
    have h0 := q_kernel f b false (x := x.1) (congrArg Prod.fst h)
    have h1 := q_kernel f b true (x := x.2) (congrArg Prod.snd h)
    have : r f false x.1 = 0 := by
      apply (global f b).injective
      rw [map_zero]
      funext i
      apply tail_global hj
      intro v
      cases v
      · exact h0 i
      · rw [e]; exact h1 i
    exact Prod.ext (r_inj f false (this.trans (map_zero _).symm))
      (r_inj f true (e.symm.trans (this.trans (map_zero _).symm)))

lemma lie_euler (hj : 0 < j) (deep : ∀ v, f.slack b v ≤ j)
    (fin : ∀ v, Finite (Q f b v j)) :
    ((Line.B p).q : ℚ) ^ ((Line.B p).lieEuler f.N.G) *
      (p : ℚ) ^ ((2*j - 1)*d) =
      Nat.card (Q f b false j) * (Nat.card (Q f b true j) : ℚ) := by
  have h := mv_cut (Line.B p).π f.N.G.vb_lieBundle.fp.qc
    (isAffineOpen_opensRange _) (isAffineOpen_opensRange _) (isAffineOpen_opensRange _)
    (UT_le p false) (UT_le p true) (cover_UP p) (UT_eq p).ge
    (read_cut f b hj deep)
  have w : Nat.card (win j) = 2*j - 1 := by
    simp [Nat.card_eq_fintype_card, win]; omega
  rw [Nat.card_fun,Nat.card_fun,w,Nat.card_fin,Nat.card_zmod,
    Nat.cast_pow,Nat.cast_pow,← pow_mul,Nat.card_prod,Nat.cast_mul] at h
  rw [show (Line.B p).q = p from Nat.card_zmod p]
  exact h

end OAI.AlgebraicGeometry.FunctionFieldBSD.Depth.Both
