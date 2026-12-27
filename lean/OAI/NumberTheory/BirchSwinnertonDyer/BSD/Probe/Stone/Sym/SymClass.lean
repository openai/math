module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Sym.SymBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Group
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Relabel.Sub

/-!
## Relabeling label classes

For `s : B.Sym` and compatible privacy fields `h : s.Maps p q`, `h.iso M`
realizes the transport of the ambient label class groups. This is
compatible with box and group formation. For a monoid of symmetries:
`Sym.action`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped ENNReal

namespace BSD.Probe.Stone.Sym
open Privacy

universe u

variable {P : Probe.{u}} {B : P.Stone} {s t : B.Sym} {p q r p' q' : B.Privacy} {U : P.C}

namespace Maps

variable (h : s.Maps p q)

include h in
theorem price {A : Type*} (x : B.L U A) :
    q.price (s.act x) = s.relabel.scale * p.price x := by
  unfold Privacy.price
  rw [s.relabel.cost_eq]
  simp only [← act_pull, h.read]

include h in
theorem amount {A : Type*} {P₁ P₂ : ∀ ⦃U⦄, B.L U A → Prop}
    (hh : ∀ ⦃U⦄ (x : B.L U A), P₂ (s.act x) ↔ P₁ x) :
    q.amount P₂ = s.relabel.scale * p.amount P₁ := by
  apply le_antisymm
  · refine q.amount_le ?_
    intro U
    obtain ⟨U,rfl⟩ := s.relabel.obj.surjective U
    rintro x hx
    obtain ⟨x,rfl⟩ := s.act.surjective x
    rw [h.price]
    exact mul_le_mul_right (p.price_le_amount ((hh _).mp hx)) _
  · conv_lhs => rw [Privacy.amount, ENNReal.mul_iSup]
    refine iSup_le ?_
    rintro ⟨U,x,hx⟩
    rw [← h.price]
    exact q.price_le_amount ((hh _).mpr hx)

include h in
theorem info (h' : s.Maps p' q') (A : Type*) :
    q'.info q A = s.relabel.scale * p'.info p A :=
  h.amount (fun _ => h'.read)

include h in
theorem width (h' : s.Maps p' q') {d : ℝ} (hw : p'.Width p d) :
    q'.Width q (s.relabel.scale * d) where
  nonneg := mul_nonneg (by positivity) hw.nonneg
  bool := by rw [h.info h', hw.bool, mul_assoc, ENNReal.ofReal_mul s.relabel.scale.coe_nonneg]; simp

variable (M : Type u) [AddCommGroup M]

def hom : p.W M ⟶ s.relabel.pull.obj (q.W M) :=
  p.desc (fun _ => q.cls.comp {
    toFun := s.act
    map_zero' := act_zero ..
    map_add' := s.act_add
  })
    (fun _ _ a x => by
      rw [Relabel.pull_res]
      change (q.W M).res (s.relabel.map a) (q.cls (s.act x)) = q.cls (s.act (B.pull a x))
      rw [res_cls, act_pull])
    (fun _ _ hx => (q.cls_eq_zero _).mpr ((h.read _).mpr hx))

variable {M}

theorem hom_cls (x : B.L U M) :
    (h.hom M) (p.cls x) = q.cls (s.act x) :=
  p.desc_cls _ _ _ x

instance : IsIso (h.hom M) := by
  rw [isIso_iff_mono_and_epi, RAb.mono_iff, RAb.epi_iff]
  constructor
  · intro U x y e
    dsimp only at e
    apply (p.W M).sheaf.sep
    apply ((p.loc_cls x).and (p.loc_cls y)).mono
    rintro V a ⟨⟨x',ex⟩,⟨y',ey⟩⟩
    rw [← ex, ← ey, cls_eq_cls, ← h.read, act_sub, ← cls_eq_cls,
      ← h.hom_cls, ← h.hom_cls, ex, ey, ← PreAb.Hom.natural, ← PreAb.Hom.natural, e]
  · intro U y
    have l := q.loc_cls (show q.W M (s.relabel.obj U) from y)
    rw [s.relabel.loc_iff] at l
    apply l.mono
    rintro V a ⟨x,hx⟩
    obtain ⟨x,rfl⟩ := s.act.surjective x
    exact ⟨p.cls x, (h.hom_cls x).trans hx⟩

variable (M)

/-- Transport on label class groups. -/
def iso : s.relabel.Iso (p.W M) (q.W M) := ⟨asIso (h.hom M)⟩

variable {M} {N : Type u} [AddCommGroup N]

@[simp]
theorem iso_cls (x : B.L U M) :
    (h.iso M).app (p.cls x) = q.cls (s.act x) := h.hom_cls x

theorem ext_cls {σ : P.Relabel} {Y : P.RAb} {e d : σ.Iso (p.W M) Y}
    (he : ∀ ⦃U⦄ (x : B.L U M), e.app (p.cls x) = d.app (p.cls x)) : e = d :=
  congrArg Relabel.Iso.mk (Iso.ext (p.W_ext he))

variable (M)

@[simp]
theorem iso_one (p : B.Privacy) :
    (maps_one p).iso M = .refl _ := ext_cls fun _ x => (maps_one p).iso_cls x

theorem iso_mul (k : t.Maps q r) :
    (k.mul h).iso M = (h.iso M).trans (k.iso M) :=
  ext_cls fun _ x => by
    change (iso (k.mul h) M).app (p.cls x) = (k.iso M).app ((h.iso M).app (p.cls x))
    rw [iso_cls, mul_act, iso_cls, iso_cls]
    rfl

theorem iso_cast (k : t.Maps p q) (e : s = t) :
    h.iso M = (k.iso M).cast (congrArg relabel e.symm) := by
  subst e; rfl

variable {M}

@[simp]
theorem conj_push (φ : M →+ N) :
    (h.iso M).conj (h.iso N) (p.push φ) = q.push φ := by
  rw [Relabel.Iso.conj_eq_iff]
  apply p.W_ext
  intro U x
  rw [RAb.comp_apply, RAb.comp_apply, Relabel.pull_map_apply]
  simp [Relabel.Iso.hom_apply]

variable (M)

theorem conj_modulo (h' : s.Maps p' q') (hle : p ≤ p') :
    (h.iso M).conj (h'.iso M) (B.modulo hle M) =
      B.modulo ((h.le_iff h').mpr hle) M := by
  rw [Relabel.Iso.conj_eq_iff]
  apply p.W_ext
  intro U x
  rw [RAb.comp_apply, RAb.comp_apply, Relabel.pull_map_apply]
  simp [Relabel.Iso.hom_apply]

variable {M}

theorem part_cls (A : (p.W M).Part) (x : B.L U M) :
    (h.iso M).part A (q.cls (s.act x)) ↔ A (p.cls x) := by
  rw [← h.iso_cls, Relabel.Iso.part_app]

theorem part_eq_iff (A : (p.W M).Part) (D : (q.W M).Part) :
    (h.iso M).part A = D ↔
      ∀ ⦃U⦄ (x : B.L U M), D (q.cls (s.act x)) ↔ A (p.cls x) := by
  rw [← (h.iso M).part.symm.injective.eq_iff, OrderIso.symm_apply_apply]
  simp only [← h.iso_cls, ← Relabel.Iso.part_symm_apply]
  exact ⟨fun e _ _ => by rw [e], fun j => le_antisymm
    (part_le_of_cls fun _ _ => (j _).mpr)
    (part_le_of_cls fun _ _ => (j _).mp)⟩

theorem sub_cls (A : Subobject (p.W M)) (x : B.L U M) :
    ((h.iso M).sub A).part (q.cls (s.act x)) ↔ A.part (p.cls x) := by
  rw [Relabel.Iso.sub_part, h.part_cls]

theorem sub_eq_iff (A : Subobject (p.W M)) (D : Subobject (q.W M)) :
    (h.iso M).sub A = D ↔
      ∀ ⦃U⦄ (x : B.L U M), D.part (q.cls (s.act x)) ↔ A.part (p.cls x) := by
  rw [← Subobject.part_injective.eq_iff, Relabel.Iso.sub_part, h.part_eq_iff]

theorem part_classes {P₁ P₂ : ∀ ⦃U⦄, B.L U M → Prop}
    (hh : ∀ ⦃U⦄ (x : B.L U M), P₂ (s.act x) ↔ P₁ x) :
    (h.iso M).part (p.classes P₁) = q.classes P₂ := by
  rw [Relabel.Iso.part_eq_iff]
  intro U x
  rw [classes_apply', classes_apply', s.relabel.loc_iff]
  apply iff_of_eq; congr 1; funext V a
  rw [Relabel.Iso.natural, map_eq_zero_iff _ (h.iso M).app.injective]
  congr! 1
  rw [← s.act.exists_congr_right]
  simp only [hh, ← h.iso_cls, AddEquiv.apply_eq_iff_eq]

theorem part_box (h' : s.Maps p' q') (A : Set M) :
    (h.iso M).part (p'.box p A) = q'.box q A := by
  apply h.part_classes
  intro U x
  rw [h'.read, ← (s.homeo U).forall_congr_right]
  simp

theorem sub_group (h' : s.Maps p' q') (M : Type u) [AddCommGroup M] :
    (h.iso M).sub (p'.group p M) = q'.group q M :=
  Subobject.part_injective (by rw [Relabel.Iso.sub_part, part_group, part_group, h.part_box h'])

/-- Transport on the subgroup of classes. -/
def groupIso (h' : s.Maps p' q') (M : Type u) [AddCommGroup M] :
    s.relabel.Iso (p'.group p M) (q'.group q M) :=
  (h.iso M).restrict (h.sub_group h' M)

@[simp]
theorem conj_arrow (h' : s.Maps p' q') :
    (h.groupIso h' M).conj (h.iso M) (p'.group p M).arrow =
      (q'.group q M).arrow :=
  Relabel.Iso.restrict_conj ..

theorem arrow_app (h' : s.Maps p' q') (x : (p'.group p M : P.RAb) U) :
    (q'.group q M).arrow ((h.groupIso h' M).app x) =
      (h.iso M).app ((p'.group p M).arrow x) :=
  (Relabel.Iso.conj_eq_iff_app ..).mp (h.conj_arrow h') x

@[simp]
theorem conj_groupMap (h' : s.Maps p' q') (φ : M →+ N) :
    (h.groupIso h' M).conj (h.groupIso h' N) (p'.groupMap p φ) =
      q'.groupMap q φ := by
  rw [← cancel_mono (q'.group q N).arrow, groupMap_arrow, ← h.conj_arrow h',
    ← Relabel.Iso.conj_comp, groupMap_arrow,
    Relabel.Iso.conj_comp _ (h.iso M), conj_arrow, conj_push]

theorem conj_ofLE (h' : s.Maps p' q') {p'' q'' : B.Privacy} (h'' : s.Maps p'' q'')
    (hle : p' ≤ p'') :
    (h.groupIso h' M).conj (h.groupIso h'' M)
        (Subobject.ofLE _ _ (group_mono hle)) =
      Subobject.ofLE _ _ (group_mono ((h'.le_iff h'').mpr hle)) := by
  rw [← cancel_mono (q''.group q M).arrow, Subobject.ofLE_arrow, ← h.conj_arrow h'',
    ← Relabel.Iso.conj_comp, Subobject.ofLE_arrow, conj_arrow]

end Maps

variable {G : Type*} [Monoid G] (ρ : G →* B.Sym) (h : ∀ g, (ρ g).Maps p p)

/-- Action on ambient class groups. -/
def action (M : Type u) [AddCommGroup M] : Relabel.Action (B.relabelHom.comp ρ) (p.W M) where
  act g := (h g).iso M
  act_one := ((h 1).iso_cast M (maps_one _) (map_one ρ)).trans (by rw [Maps.iso_one])
  act_mul g k :=
    ((h _).iso_cast M ((h g).mul (h k)) (map_mul ρ g k)).trans (by rw [(h k).iso_mul M (h g)])

def groupAction (h' : ∀ g, (ρ g).Maps p' p') (M : Type u) [AddCommGroup M] :
    Relabel.Action (B.relabelHom.comp ρ) (p'.group p M) :=
  (action ρ h M).restrict fun g => (h g).sub_group (h' g) M

variable (M : Type u) [AddCommGroup M]

theorem action_act (g : G) : (action ρ h M).act g = (h g).iso M := rfl

theorem groupAction_act (h' : ∀ g, (ρ g).Maps p' p') (g : G) :
    (groupAction ρ h h' M).act g = (h g).groupIso (h' g) M := rfl

end BSD.Probe.Stone.Sym

end OAI.NumberTheory.BirchSwinnertonDyer
