module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Geometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.RecoveryTheorem

/-! # Fixed cubic tower: full faithfulness -/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery

open BSD BSD.Common Abelian CategoryTheory
variable {m : Mark} {K : Base} [NumberField K]
  {M : Type} [Field M] [NumberField M] [Algebra K M]

local notation "Letter" => M →ₐ[K] Ω
local notation "H" => K.fixingSubgroup
local notation "C" => G ⧸ K.fixingSubgroup

namespace Frame

variable {W A : Type} [AddCommGroup W] [AddCommGroup A] (T : Frame K M W A)

lemma cover [Fintype C] (h : T.SumZero) (a : Letter) (x : W) :
    ∑ c : C, T.act c.out (T.piece a (T.display x c)) = x := by
  have p := fun c => T.contains_piece h a (T.display x c) (h _)
  exact T.display_inj (funext fun c => funext fun i =>
    (T.display_paste _ (fun d => (p d).1) c i).trans ((p c).2 i))

variable {W' B : Type} [AddCommGroup W'] [AddCommGroup B] {T} {T' : Frame K M W' B}

lemma Pair.ext_restrict (p : T.Pair m T') (h : T.SumZero)
    {u v : W →+ W'} (hu : T.Inter T' u) (hv : T.Inter T' v)
    (he : p.restrict u = p.restrict v) : u = v := by
  have := (H).quotient_finite_of_isOpen K.fixingSubgroup_isOpen
  let := Fintype.ofFinite (G ⧸ K.fixingSubgroup)
  have first (x) : u (T.anti p.e.a p.e.b x) = v (T.anti p.e.a p.e.b x) := by
    change u (T.sectionMap p.e x) = v (T.sectionMap p.e x)
    rw [← p.section_restrict hu, ← p.section_restrict hv, he]
  have all (i j : Letter) (ne : i ≠ j) (x) : u (T.anti i j x) = v (T.anti i j x) := by
    obtain ⟨g, rfl, rfl⟩ := p.left.sym.pair p.e.ne i j ne
    obtain ⟨x, rfl⟩ : ∃ y, T.coeff g y = x := by
      refine ⟨T.coeff g⁻¹ x, ?_⟩
      change (T.coeff g * T.coeff g⁻¹) x = _
      rw [← map_mul, mul_inv_cancel, map_one, AddMonoid.End.one_apply]
    rw [← T.act_anti p.e.ne, hu, hv, first]
  ext x
  rw [← T.cover h p.e.a x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hu, hv, piece, map_sum u, map_sum v]
  classical
  exact congrArg _ (Finset.sum_congr rfl fun i hi => all i _ (Finset.mem_erase.mp hi).1 _)
end Frame

namespace Hom

variable (M) {A B : AV K}
local notation "X" => Inner M A Variant.kernel
local notation "Y" => Inner M B Variant.kernel
local notation "XA" => Out M A Variant.kernel
local notation "YB" => Out M B Variant.kernel

def fullMap (u : A.Hom B) : (Full M A).Hom (Full M B) :=
  AV.resMap K (u.bc (algebraMap K M))

def innerMap (u : A.Hom B) : (X).Hom Y :=
  GS.kerLift (u := B.resTrace M) (incl M A .kernel ≫ fullMap M u)
    (by
      have h : fullMap M u ≫ B.resTrace M = A.resTrace M ≫ u :=
        (GS.resTrace_naturality _ u).symm
      rw [Category.assoc, h, ← Category.assoc]
      have hz : incl M A .kernel ≫ A.resTrace M = 0 := GS.kerι_comp _
      rw [hz, Limits.zero_comp])

def map : A.Hom B →+ (XA).Hom YB where
  toFun u := AV.resMap ℚ (innerMap M u)
  map_zero' := by ext; apply Subtype.ext; rfl
  map_add' _ _ := by ext; apply Subtype.ext; rfl

local notation "η" => algebraMap K Ω
local notation "η₀" => algebraMap ℚ Ω

lemma proj_map (u : A.Hom B) (i : Letter) (x) :
    Coord.proj B .kernel i ((map M u).onPts Ω x) =
    u.onPts _ (Coord.proj A .kernel i x) := by
  have h : (map M u).bc η₀ ≫ Outer.pr Y = Outer.pr X ≫ (innerMap M u).bc η :=
    GS.resMap_resCoord _ _ _
  have h' : (innerMap M u).bc η ≫ (incl M B .kernel).bc η =
      (incl M A .kernel).bc η ≫ (fullMap M u).bc η := rfl
  have h'' : (fullMap M u).bc η ≫ Middle.pr B i = Middle.pr A i ≫ u.bc η :=
    GS.resMap_resBCoord _ _ _
  change Coord.e B (((map M u).bc η₀ ≫ Coord.pr B .kernel i).app (.id Ω) x) = _
  rw [Coord.pr, ← Category.assoc, h, Category.assoc, ← Category.assoc _ _ (Middle.pr B i),
    h', Category.assoc, h'']
  exact (u.naturality _ (axis K).toAlgHom.comp_algebraMap _).symm

variable {M} {ℓ : Nat.Primes} {hℓ : ℓ ≠ m.p}

variable (p : ((tateProbe ℓ hℓ).frame M A .kernel).Pair m ((tateProbe ℓ hℓ).frame M B .kernel))
  (he : p.e' = p.e)

def readMap (u : (XA).Hom YB) : A.Tp ℓ →+ B.Tp ℓ :=
  p.restrict (u.onTp ℓ).toAddMonoidHom

lemma ext_readMap : Function.Injective (readMap p) := by
  intro u v h
  have h' : (u.onTp ℓ).toAddMonoidHom = (v.onTp ℓ).toAddMonoidHom :=
    p.ext_restrict ((tateProbe ℓ hℓ).sum_zero M A)
      (fun g x => GS.onTp_intertwines ℓ u g x) (fun g x => GS.onTp_intertwines ℓ v g x) h
  exact Descent.faithful_out ℓ (fun x => congr($(h') x))

include he

lemma read (u : A.Hom B) (x) : readMap p (map M u) x = u.onTp ℓ x := by
  refine Tate.ext fun n => ?_
  change Coord.proj B .kernel p.e'.a ((map M u).onPts Ω
    (Coord.insert A .kernel p.e.a p.e.b (x n))) = _
  rw [proj_map, he, Coord.proj_l _ _ p.e.ne]
  rfl

include p in
lemma bijective : Function.Bijective (map M (A := A) (B := B)) := by
  constructor
  · intro u v huv
    exact Descent.faithful_in ℓ (fun x => by rw [← read p he, ← read p he, huv])
  · intro u
    obtain ⟨v, hv⟩ := (lift p u).descend
    exact ⟨v, ext_readMap p (AddMonoidHom.ext fun x => (read p he v x).trans (hv x))⟩

end Hom

/-- Also works for the symmetric extensions. -/
lemma fullFaithfulPair (b : GoodBase m K) (s : SymmetricExtension m K M)
    (A B : AV K) (ha : GoodAt m A.spec) (hb : GoodAt m B.spec) :
    FullFaithfulPair M A.spec B.spec := by
  obtain ⟨ℓ, hℓ⟩ := exists_ne m.p
  obtain ⟨τ, ⟨e⟩⟩ := s.edge
  let P := tateProbe ℓ hℓ
  let p : (P.frame M A .kernel).Pair m (P.frame M B .kernel) :=
    ⟨⟨P.calm _ b.le ha, s⟩, ⟨P.calm _ b.le hb, s⟩, fun _ => .rfl, τ, e, e⟩
  let eq := (homLinearEquiv _ _).toAddEquiv.trans
    ((AddEquiv.ofBijective _ (Hom.bijective p rfl)).trans (homLinearEquiv _ _).symm.toAddEquiv)
  dsimp +instances only [FullFaithfulPair, output, inner, Points.traceKernel]
  rw [A.toGS.spec_resTrace M, B.toGS.spec_resTrace M]
  exact ⟨eq, fun _ _ _ _ _ => rfl⟩

open Filter in
theorem fullFaithfulness : FullFaithfulness where
  hom _ _ _ _ _ _ _ _ _ _ b c ha hb :=
    fullFaithfulPair b c.symmetricExtension ha.av hb.av
  marking K _ inputs h := by
    have ev : ∀ᶠ p : Nat.Primes in cofinite, ∀ A ∈ inputs, GoodAt (Mark.standard p) A := by
      induction inputs with
      | nil => simp
      | cons A t ih =>
        simp only [List.forall_mem_cons] at h ⊢
        exact (good_cofinite K h.1.av).and (ih h.2)
    obtain ⟨_, sp, hp⟩ := ((frequent_split K).and_eventually ev).exists
    exact ⟨_, sp.base _ _, sp, hp⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery
