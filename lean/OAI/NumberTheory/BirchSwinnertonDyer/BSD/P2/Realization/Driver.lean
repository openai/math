module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Iron
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.WorldAxial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.UpCapacity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Capacity
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.CategoryTheory CategoryTheory Limits SharedCat Probe P3.Support P3.CoeffMod
open scoped ENNReal

variable {R : Realization} {m : ℕ}
abbrev Driver.Amb (R : Realization) (m : ℕ) := R.q.up.W (cyc m)

/-- Partial operator. -/
structure Driver (R : Realization) (m : ℕ) where
  src : R.sat.RAb
  π : src ⟶ Driver.Amb R m
  σ : src ⟶ Driver.Amb R m
  mono : Mono π

attribute [instance] Driver.mono
namespace Driver
variable (d : Driver R m) {X Y : R.sat.RAb}

def Pair (f g : X ⟶ Driver.Amb R m) : Prop :=
  ∃ k, k ≫ d.π = f ∧ k ≫ d.σ = g

def Controls (A : Subobject (Driver.Amb R m)) : Prop :=
  ∃ e : (A : R.sat.RAb) ⟶ (A : R.sat.RAb), d.Pair A.arrow (e ≫ A.arrow)

variable {d} {f g f' g' : X ⟶ Amb R m} {A : Subobject (Amb R m)}

theorem Pair.comp (h : d.Pair f g) (k : Y ⟶ X) : d.Pair (k ≫ f) (k ≫ g) := by
  obtain ⟨l,rfl,rfl⟩ := h
  exact ⟨_,Category.assoc ..,Category.assoc ..⟩

theorem Pair.add (h : d.Pair f g) (h' : d.Pair f' g') : d.Pair (f + f') (g + g') := by
  obtain ⟨l,rfl,rfl⟩ := h
  obtain ⟨l',rfl,rfl⟩ := h'
  exact ⟨l+l',by simp,by simp⟩

theorem Pair.unique (h : d.Pair f g) (h' : d.Pair f g') : g = g' := by
  obtain ⟨l,rfl,rfl⟩ := h
  obtain ⟨l',e,rfl⟩ := h'
  rw [cancel_mono] at e
  rw [e]

theorem Controls.factors (c : d.Controls A) (h : d.Pair f g) (hf : A.Factors f) :
    A.Factors g := by
  obtain ⟨e,p⟩ := c
  have k := p.comp (A.factorThru f hf)
  rw [A.factorThru_arrow, ← Category.assoc] at k
  rw [h.unique k]
  exact Subobject.factors_comp_arrow ..

private abbrev K (m : ℕ) := (cyc m : Type)
private abbrev K₂ (m : ℕ) := K m × K m
private abbrev fork₁ : K m →+ K₂ m := AddMonoidHom.inl _ _
private abbrev fork₂ : K m →+ K₂ m := AddMonoidHom.inr _ _
private abbrev fst : K₂ m →+ K m := AddMonoidHom.fst _ _
private abbrev snd : K₂ m →+ K m := AddMonoidHom.snd _ _

variable (x : End (R.Wmod m))

private def graph : R.Wmod m ⟶ R.q.up.W (K₂ m) :=
  R.embed .base _ ≫ R.q.up.push fork₁ +
    x.asHom ≫ R.embed .base _ ≫ R.q.up.push fork₂

private theorem graph_fst : graph x ≫ R.q.up.push fst = R.embed .base _ := by
  simp [graph,← Stone.Privacy.push_comp,fst,fork₁,fork₂]

private theorem graph_snd : graph x ≫ R.q.up.push snd = x.asHom ≫ R.embed .base _ := by
  simp [graph,← Stone.Privacy.push_comp,snd,fork₁,fork₂]

private instance : Mono (graph x) := mono_of_mono_fac (graph_fst x)

private theorem graph_le : Subobject.mk (graph x) ≤ R.labels .base (K₂ m) := by
  let l := (R.field .base).groupMap R.q.up
    (fork₁ (m := m))
  let r := (R.field .base).groupMap R.q.up
    (fork₂ (m := m))
  refine Subobject.mk_le_of_comm (l + x.asHom ≫ r) ?_
  simp [l,r,labels,Stone.Privacy.groupMap_arrow]; rfl

private theorem graph_mono :
    Mono ((Subobject.mk (graph x)).arrow ≫ R.q.up.push fst) := by
  rw [← Iso.hom_inv_id_assoc (Subobject.underlyingIso (graph x)) (_ ≫ _),
      Subobject.underlyingIso_arrow_assoc, graph_fst]
  infer_instance

private theorem graph_injective :
    Function.Injective (fun x : End (R.Wmod m) => Subobject.mk (graph x)) := by
  intro x y e
  obtain ⟨u,h⟩ : ∃ u, u ≫ graph y = graph x := ⟨_, Subobject.ofMkLEMk_comp e.le⟩
  have eu : u = 𝟙 _ := by
    rw [←cancel_mono (R.embed .base (cyc m)), Category.id_comp,
      ← graph_fst y, ← Category.assoc, h, graph_fst, graph_fst]
  rw [eu, Category.id_comp] at h
  change x.asHom = y.asHom
  rw [←cancel_mono (R.embed .base (cyc m)),←graph_snd,←graph_snd,h]

private theorem graph_act (g : R.Γ) :
    ((R.upAction _).act g).sub (Subobject.mk (graph x)) =
      Subobject.mk (graph ((R.modAction m).endPerm g x)) := by
  let a := (R.modAction m).act g
  let b := (R.upAction (K m)).act g
  have e : a.conj b (R.embed .base _) = R.embed .base _ :=
    R.conj_embed g _ _
  have h : a.conj a x.asHom = ((R.modAction m).endPerm g x).asHom := rfl
  rw [← imageSubobject_mono,a.sub_image, ←imageSubobject_mono]
  unfold graph
  rw [map_add,
    a.conj_comp b,a.conj_comp a,a.conj_comp b,e,h,R.upAction_push,R.upAction_push]

private theorem graph_fixed {T}
    (hx : Digits.Quiet T x) :
    R.AxiallyOver T (Subobject.mk (graph x)) := by
  intro g ho hg
  rw [graph_act,show (R.modAction m).endPerm g x = x from hx g ho hg]

theorem stable [NeZero m] [R.World] :
    ∃ t : Set ℝ, t.Countable ∧ Digits.Quiet t x := by
  obtain ⟨t,ct,h⟩ := R.axial_countable _ (graph_le x)
  refine ⟨t,ct, fun g ho hg => graph_injective ?_⟩
  dsimp only
  change Subobject.mk (graph ((R.modAction m).endPerm g x)) = _
  rw [←graph_act]
  exact h g ho hg

/-- Extend any operator on the reference group axially fixed over countable T. -/
theorem extend [NeZero m] [R.World] {T} (ht : T.Countable)
    (hx : Digits.Quiet T x) :
    ∃ d : Driver R m,
      d.Pair (R.embed .base _) (x.asHom ≫ R.embed .base _) ∧
      ∀ S, R.Free T S → ∀ {v}, S.Width R.q v →
        d.Controls (S.up.group R.q.up (cyc m)) := by
  obtain ⟨E,h⟩ := R.axial_extend ht _ (graph_le x) (graph_fixed x hx)
  have le : Subobject.mk (graph x) ≤ E :=
    h.inf_base.ge.trans inf_le_left
  let d : Driver R m := {
    src := E
    π := E.arrow ≫ R.q.up.push fst
    σ := E.arrow ≫ R.q.up.push snd
    mono := h.mono _ (graph_mono x)
  }
  refine ⟨d,?_,?_⟩
  · unfold Pair
    dsimp only [d]
    refine ⟨(Subobject.underlyingIso (graph x)).inv ≫ Subobject.ofLE _ _ le, ?_,?_⟩
    · rw [Category.assoc,Subobject.ofLE_arrow_assoc,Subobject.underlyingIso_arrow_assoc,graph_fst]
    · rw [Category.assoc,Subobject.ofLE_arrow_assoc,Subobject.underlyingIso_arrow_assoc,graph_snd]
  intro S hS v W
  let B := S.up.group R.q.up (cyc m)
  let A := E ⊓ S.up.group R.q.up (K₂ m)
  let i : (A : R.sat.RAb) ⟶ d.src := Subobject.ofLE _ _ inf_le_left
  let r := Subobject.ofLE A _ inf_le_right
  let p : (A : R.sat.RAb) ⟶ (B : R.sat.RAb) := r ≫ S.up.groupMap R.q.up fst
  let q : (A : R.sat.RAb) ⟶ (B : R.sat.RAb) := r ≫ S.up.groupMap R.q.up snd
  have ep : p ≫ B.arrow = i ≫ d.π := by
    simp [p,i,r,B,d,Stone.Privacy.groupMap_arrow]
  have eq : q ≫ B.arrow = i ≫ d.σ := by
    simp [q,i,r,B,d,Stone.Privacy.groupMap_arrow]
  have e : esize A = esize B := by
    rw [h.scale hS W,esize_mk]
    change _ * esize (R.labels .base (cyc m)) = _
    rw [labels,(R.field_width _).esize_group,W.up.esize_group,
      vol_volume,Box.volume_base,one_mul,ENNReal.ofReal_mul W.nonneg]
  have : Mono i := by unfold i; infer_instance
  have : Mono d.π := d.mono
  have : Mono p := mono_of_mono_fac ep
  have : IsIso p :=
    isIso_of_mono_of_elen_le _ e.ge (by
      change esize A ≠ ∞
      rw [e,W.up.esize_group]
      exact ENNReal.ofReal_ne_top)
  change d.Controls B
  refine ⟨inv p ≫ q, inv p ≫ i, ?_,?_⟩
  · rw [Category.assoc,← ep, IsIso.inv_hom_id_assoc]
  · rw [Category.assoc,← eq,← Category.assoc]

end Driver
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
