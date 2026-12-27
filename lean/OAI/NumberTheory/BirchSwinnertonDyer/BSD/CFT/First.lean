module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.UnitIndex

/-!
# First inequality

For a cyclic character cutting out L/K and S sufficiently large, the
local norm indices multiply as

* norm index on S-ideles = weight = product of local extension degrees;
* norm index on S-units = weight / order of character (`UnitIndex`).

Consequently norm index on classes = order of character times a defect
measuring Hasse norm failure. In particular an upper bound by the order
will yield equality and Hasse norm.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT

open Topology Filter RestrictedProduct

open Subgroup
open scoped FiberAlg

variable {K : Type} [Field K] [NumberField K] [Places K]
variable {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]

def normBlock (v : Place K) : Ide L →* v.Completionˣ where
  toFun x := ∏ w : Fiber L v, normTo v.Completion (x w.1)
  map_one' := Finset.prod_eq_one (fun _ _ => map_one (normTo _))
  map_mul' x y := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun _ _ => map_mul (normTo _) ..)

lemma tower_U_norm {v : Place K} {w : Place L} [NormedAlgebra v.Completion w.Completion]
    (h : v.IsCompletionTower w) {x : w.Completionˣ} (hx : x ∈ U w) :
    normTo v.Completion x ∈ U v := by
  refine ⟨tower_O_norm h hx.1,?_⟩
  rw [← map_inv]
  exact tower_O_norm h hx.2

lemma normBlock_U (v : Place K) (x : Ide L) (h : ∀ w : Fiber L v, x w.1 ∈ U w.1) :
    normBlock v x ∈ U v :=
  prod_mem (fun w _ => tower_U_norm (fiberTower w) (h w))

variable (K) in
def normIde : Ide L →* Ide K where
  toFun x := ⟨fun v => normBlock v x, (fiber_tail (Place.below K) x.2).mono (fun v => normBlock_U v x)⟩
  map_one' := RestrictedProduct.ext _ _ fun _ => map_one (normBlock _)
  map_mul' _ _ := RestrictedProduct.ext _ _ fun _ => map_mul (normBlock _) _ _

lemma normIde_principal (x : Lˣ) : normIde K (principal L x) = principal K (normTo K x) :=
  RestrictedProduct.ext _ _ (norm_prod x)

lemma normIde_inject {v : Place K} (w : Fiber L v) (x : w.1.Completionˣ) :
    normIde K (inject w.1 x) = inject v (normTo v.Completion x) := by
  classical
  apply RestrictedProduct.ext
  intro u
  change ∏ y : Fiber L u, normTo u.Completion (inject w.1 x y.1) = _
  by_cases h : u = v
  · subst u
    rw [Finset.prod_eq_single w,inject_same,inject_same]
    · intro y _ hy
      rw [inject_ne _ _ _ (mt Subtype.ext hy),map_one]
    · simp
  rw [inject_ne _ _ _ h]
  refine Finset.prod_eq_one (fun y _ => ?_)
  have e : y.1 ≠ w.1 := fun g => h (y.property.symm.trans ((congrArg _ g).trans w.property))
  rw [inject_ne _ _ _ e,map_one]

namespace GChar
variable (m : GChar K)

/-- Everywhere-local norms. -/
def locNorm : Subgroup (Ide K) where
  carrier := {x | ∀ v, x v ∈ m.N v}
  one_mem' _ := one_mem _
  mul_mem' hx hy v := mul_mem (hx v) (hy v)
  inv_mem' hx v := inv_mem (hx v)

lemma locNorm_open : IsOpen (m.locNorm : Set (Ide K)) :=
  m.locNorm.isOpen_of_mem_nhds (RP.box_nhds U_open (x:=1) (fun v => (m.N_open v).mem_nhds ((m.N v).one_mem)) m.N_tail)

def classNorm := m.locNorm.map q

lemma classNorm_open : IsOpen (m.classNorm : Set (Classes K)) :=
  open_q.isOpenMap _ m.locNorm_open

lemma inject_N (v) {x} (hx : x ∈ m.N v) : q (inject v x) ∈ m.classNorm := by
  refine ⟨_, fun u => ?_, rfl⟩
  by_cases e : u = v
  · subst u; rwa [inject_same]
  rw [inject_ne _ _ _ e]; exact one_mem _

variable [IsGalois K L] {m} (c : m.Cuts L)

include c in
lemma normIde_loc (x : Ide L) : normIde K x ∈ m.locNorm := by
  intro v
  change ∏ w : Fiber L v, normTo v.Completion (x w.1) ∈ _
  refine prod_mem fun w _ => ?_
  rw [c.N_eq (fiberTower w)]
  exact ⟨_,rfl⟩

namespace Large

private theorem split_index {B C : Type} [CommGroup B] [CommGroup C]
    {H L : Subgroup B} (h : H ≤ L) (q : B →* C) :
    H.relIndex (q.ker ⊓ L) * (H.map q).relIndex (L.map q) = H.relIndex L := by
  rw [← relIndex_comap, comap_map_eq,
    ← relIndex_sup_left _ H, ← sup_inf_assoc_of_le _ h, relIndex_inf_mul_relIndex,
    inf_of_le_left le_sup_left]


variable {S : Finset (Place K)} (s : m.Large L S)
include s

omit [IsGalois K L] in
private lemma image_restrict : (restricted (S : Set (Place K))).map q = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := open_q.surjective x
  obtain ⟨k,h⟩ := s.clears y
  exact ⟨_,h,by rw [map_div,q_one]; exact div_one (q y)⟩

include c in
private lemma image_loc : (m.locNorm ⊓ restricted (S : Set (Place K))).map q = m.classNorm := by
  let H := (m.locNorm ⊓ restricted (S : Set (Place K))).map q
  have o : IsOpen (H : Set (Classes K)) := open_q.isOpenMap _ (m.locNorm_open.inter (restricted_open (S : Set (Place K))))
  have lift (x : Ide L) : q (normIde K x) ∈ H := by
    obtain ⟨k,h⟩ := s.upstairs x
    refine ⟨normIde K (x / principal L k),⟨normIde_loc c _,fun v hv => ?_⟩, ?_⟩
    · exact normBlock_U _ _ (fun w => h w.1 (by change w.1.below K ∉ S; rwa [w.property]))
    · rw [map_div,normIde_principal,map_div,q_one]
      exact div_one _
  refine le_antisymm (map_mono inf_le_left) ?_
  rintro _ ⟨x,hx,rfl⟩
  apply (H.isClosed_of_isOpen o).mem_of_tendsto ((hasProd_inject x).map q open_q.continuous)
  refine .of_forall (fun _ => prod_mem (fun v _ => ?_))
  obtain ⟨w,e⟩ := Place.below_surjective K L v
  let w' : Fiber L v := ⟨w,e⟩
  generalize w' = w'
  have n := hx v
  rw [c.N_eq (fiberTower w')] at n
  obtain ⟨y,hy⟩ := n
  have t := lift (inject w'.val y)
  rwa [normIde_inject w', show normTo v.Completion y = x v from hy] at t

omit [IsGalois K L] in
private lemma local_weight :
    (m.locNorm ⊓ restricted (S : Set (Place K))).relIndex (restricted (S : Set (Place K))) = m.weight S := by
  let f : Ide K →* (∀ i : S, i.1.Completionˣ ⧸ m.N i) :=
    { toFun x i := QuotientGroup.mk' _ (x i.1)
      map_one' := funext fun i => map_one (QuotientGroup.mk' (m.N i))
      map_mul' := fun x y => funext fun i => map_mul (QuotientGroup.mk' (m.N i)) (x i.1) (y i.1) }
  have ker (x : Ide K) : x ∈ f.ker ↔ ∀ v ∈ S, x v ∈ m.N v := by
    rw [MonoidHom.mem_ker,funext_iff,Subtype.forall]
    exact forall_congr' fun _ => forall_congr' fun _ => QuotientGroup.eq_one_iff _
  have eq : m.locNorm ⊓ restricted (S : Set (Place K)) = f.ker ⊓ restricted (S : Set (Place K)) := by
    apply le_antisymm (fun x hx => ⟨(ker x).mpr (fun _ _ => hx.1 _),hx.2⟩)
    rintro x ⟨k,h⟩
    refine ⟨fun v => ?_,h⟩
    by_cases e : v ∈ S
    · exact (ker _).mp k _ e
    · cases v with
      | finite v => exact m.U_le_N (s.good v e) (h _ e)
      | infinite v => exact (e (s.arch v)).elim
  have surj : (restricted (S : Set (Place K))).map f = (⊤ : Subgroup (∀ i : S, i.1.Completionˣ ⧸ m.N i)) := by
    classical
    apply top_unique
    intro x _
    choose y h using fun i => QuotientGroup.mk_surjective (x i)
    let a (v : Place K) : v.Completionˣ := if hv : v ∈ S then y ⟨v,hv⟩ else 1
    have b : ∀ v ∉ S, a v ∈ U v := by
      intro v hv; unfold a; rw [_root_.dite_eq_right hv]; exact one_mem _
    refine ⟨⟨a,Eventually.mono S.finite_toSet.compl_mem_cofinite b⟩,b,?_⟩
    funext i
    change QuotientGroup.mk' (m.N i) (a i.1) = _
    unfold a; rw [_root_.dite_eq_left i.property]
    exact h i
  rw [eq,inf_relIndex_right,relIndex_ker _ (G':=∀ i : S, i.1.Completionˣ ⧸ m.N i) f,surj,card_top,Nat.card_pi]
  simp_rw [← index_eq_card,m.N_index]
  exact S.prod_attach (fun v => (m.atV v).order)

include c

private lemma count :
    (m.locNorm.comap (principal K)).relIndex (units S) * m.classNorm.index = m.weight S := by
  let R := restricted (S : Set (Place K))
  have eq := split_index (C:=Classes K) (show m.locNorm ⊓ R ≤ R from inf_le_right) q
  have ker : (units S).map (principal K) = q.ker ⊓ R := by
    unfold units
    rw [map_comap_eq]; congr 1
    exact (QuotientGroup.ker_mk' _).symm
  rw [s.image_loc c,s.image_restrict,s.local_weight,relIndex_top_right] at eq
  rw [relIndex_comap,ker]
  have same : (m.locNorm ⊓ R).relIndex (q.ker ⊓ R) = m.locNorm.relIndex (q.ker ⊓ R) := by
    rw [← inf_relIndex_right,inf_assoc,inf_eq_right.mpr inf_le_right,inf_relIndex_right]
  rwa [same] at eq

lemma defect :
    let H := (units (above L S)).map (normTo K)
    let D := m.locNorm.comap (principal K) ⊓ units S
    H ≤ D ∧ 0 < m.classNorm.index ∧ m.classNorm.index = m.order * H.relIndex D := by
  let := c.cyclic
  intro H D
  have le : H ≤ D := by
    apply le_inf _ s.norm_mem
    rintro _ ⟨x,_,rfl⟩
    exact c.norm_local x
  have cnt : D.relIndex (units S) * m.classNorm.index = m.weight S := by
    unfold D
    rw [inf_relIndex_right,s.count c]
  have p : 0 < D.relIndex (units S) * m.classNorm.index := cnt.symm ▸ m.weight_pos S
  obtain ⟨p,r⟩ := mul_ne_zero_iff.mp p.ne'
  refine ⟨le,Nat.pos_of_ne_zero r,Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero p) ?_⟩
  rw [cnt,mul_comm, mul_assoc, relIndex_mul_relIndex _ _ _ le inf_le_right,s.index c]

end Large

variable (m)
lemma first : m.order ≤ m.classNorm.index := by
  apply m.with_extension; intro L _ _ _ _ _ c
  obtain ⟨_,s⟩ := (m.eventually_large L).exists
  obtain ⟨_,p,e⟩ := s.defect c
  exact Nat.le_of_dvd p ⟨_,e⟩

lemma hasse_of_upper (g : m.classNorm.index ≤ m.order) (x : Kˣ) :
    x ∈ m.norms ↔ ∀ v, atPlace v x ∈ m.N v := by
  apply m.with_extension; intro L _ _ _ _ _ c
  rw [c.norms]
  constructor
  · rintro ⟨y,rfl⟩; exact c.norm_local y
  intro h
  obtain ⟨S,s,hx⟩ := ((m.eventually_large L).and (RP.tail (principal K x).2)).exists
  obtain ⟨le,p,e⟩ := s.defect c
  rw [le_antisymm g m.first,eq_comm,mul_eq_left₀ m.pos.ne',relIndex_eq_one] at e
  obtain ⟨y,_,hy⟩ := e (show x ∈ _ from ⟨h,hx⟩)
  exact ⟨y,hy⟩

end GChar
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT
