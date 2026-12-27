module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Sym.SymClass
public import Mathlib.Data.ZMod.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Finite


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.Probe.Stone.Privacy

open RAb

variable {P : Probe.{0}} {B : P.Stone} {q p : B.Privacy} {U V : P.C}

section
variable {M : Type} [AddCommGroup M]

def Passes (X : Subobject (q.W M)) (x : B.L U M) : Prop :=
  X.part (q.cls x)

namespace Passes
variable {X Y : Subobject (q.W M)} {x y : B.L U M}

theorem mono (hx : Passes X x) (hle : X ≤ Y) : Passes Y x :=
  Subobject.part_mono hle hx

theorem pull (hx : Passes X x) (a : V ⟶ U) : Passes X (B.pull a x) := by
  simpa [Passes] using X.part.res a hx

theorem of_read (hx : q.read x) : Passes X x := by
  rw [Passes,(q.cls_eq_zero _).mpr hx]
  exact X.part.zero

theorem const (c : M) : Passes X (LocallyConstant.const (B.X U) c) :=
  of_read (read_const _ _)

theorem add (hx : Passes X x) (hy : Passes X y) : Passes X (x+y) := by
  rw [Passes,map_add]; exact X.isGroup_part.add hx hy

theorem sub (hx : Passes X x) (hy : Passes X y) : Passes X (x-y) := by
  rw [Passes,map_sub,sub_eq_add_neg]
  exact X.isGroup_part.add hx (X.isGroup_part.neg hy)

theorem of_loc (h : Loc (fun a => Passes X (B.pull a x))) : Passes X x :=
  X.part.of_loc (by simpa only [res_cls,Passes] using h)

theorem group_iff (hle : q ≤ p) : Passes (p.group q M) x ↔ p.read x :=
  cls_group_iff hle x

theorem act_iff {t : B.Sym} (h : t.Maps q p) :
    Passes ((h.iso M).sub X) (t.act x) ↔ Passes X x :=
  h.sub_cls X x

theorem inf : Passes (X ⊓ Y) x ↔ Passes X x ∧ Passes Y x := by
  rw [Passes,Subobject.part_inf]; rfl

theorem iSup {ι : Sort*} [Nonempty ι] {f : ι → Subobject (q.W M)}
    (hd : Directed (· ≤ ·) f) :
    Passes (⨆ i, f i) x ↔ Loc (fun a => ∃ i, Passes (f i) (B.pull a x)) := by
  simp only [Passes,Subobject.part_iSup f hd,Part.iSup_apply,res_cls]

theorem loc_split (hx : Passes (X ⊔ Y) x) :
    Loc (fun a => ∃ u v, Passes X u ∧ Passes Y v ∧ B.pull a x = u + v) := by
  rw [Passes,Subobject.part_sup,Part.add_apply] at hx
  apply hx.bind
  rintro V a ⟨u,v,hu,hv,he⟩
  apply (q.loc_cls u).mono
  rintro W b ⟨y,hy⟩
  refine ⟨y,B.pull (b ≫ a) x - y,?_,?_,(add_sub_cancel ..).symm⟩
  · rw [Passes,hy]
    exact X.part.res b hu
  · rw [Passes,map_sub,hy,← res_cls,Pre.res_comp,← he,PreAb.res_add,add_sub_cancel_left]
    exact Y.part.res b hv

end Passes
end

section
variable {M : Type} [CommRing M]

def Products (X Y Z : Subobject (q.W M)) : Prop :=
  ∀ ⦃U⦄ ⦃x y : B.L U M⦄, Passes X x → Passes Y y → Passes Z (x*y)

namespace Products
variable {X Y Z X' Y' Z' : Subobject (q.W M)}

theorem symm (h : Products X Y Z) : Products Y X Z :=
  fun _ y x hy hx => mul_comm x y ▸ h hx hy

theorem mono (h : Products X Y Z) (hx : X' ≤ X) (hy : Y' ≤ Y) (hz : Z ≤ Z') :
    Products X' Y' Z' :=
  fun _ _ _ h₁ h₂ => (h (h₁.mono hx) (h₂.mono hy)).mono hz

theorem inf (h : Products X Y Z) (h' : Products X Y Z') : Products X Y (Z ⊓ Z') :=
  fun _ _ _ hx hy => Passes.inf.mpr ⟨h hx hy,h' hx hy⟩

theorem group (hle : q ≤ p) : Products (p.group q M) (p.group q M) (p.group q M) := by
  intro U x y
  simp only [Passes.group_iff hle]
  exact fun hx hy => hx.zipWith hy (· * ·)

theorem act (h : Products X Y Z) {t : B.Sym} (k : t.Maps q p) :
    Products ((k.iso M).sub X) ((k.iso M).sub Y) ((k.iso M).sub Z) := by
  intro U
  obtain ⟨U,rfl⟩ := t.relabel.obj.surjective U
  intro x y
  obtain ⟨x,rfl⟩ := t.act.surjective x
  obtain ⟨y,rfl⟩ := t.act.surjective y
  rw [show t.act x * t.act y = t.act (x*y) from rfl]
  simp only [Passes.act_iff]
  exact fun hx hy => h hx hy

theorem sup_left (h : Products X Y Z) (h' : Products X' Y Z) :
    Products (X ⊔ X') Y Z := by
  intro U x y hx hy
  apply Passes.of_loc
  apply hx.loc_split.mono
  rintro V a ⟨u,v,hu,hv,he⟩
  change Passes Z (B.pull a x * B.pull a y)
  rw [he,add_mul]
  exact (h hu (hy.pull a)).add (h' hv (hy.pull a))

theorem sup_right (h : Products X Y Z) (h' : Products X Y' Z) :
    Products X (Y ⊔ Y') Z :=
  (h.symm.sup_left h'.symm).symm

theorem iSup_left {ι : Sort*} [Nonempty ι] {f : ι → Subobject (q.W M)}
    (hd : Directed (· ≤ ·) f) (h : ∀ i, Products (f i) Y Z) :
    Products (⨆ i, f i) Y Z := by
  intro U x y hx hy
  apply Passes.of_loc
  apply ((Passes.iSup hd).mp hx).mono
  rintro V a ⟨i,hi⟩
  exact h i hi (hy.pull a)

open Filter Topology

/-- Closure under approximation (first and output variables),
in the directed gaps needed for imposing conditions. -/
theorem lim_left {ι : Type*} {l : Filter ι} [l.NeBot]
    {f g : ι → Subobject (q.W M)}
    (hf : Tendsto (fun i => h X.part (f i).part) l (𝓝 0))
    (hg : Tendsto (fun i => h (g i).part Z.part) l (𝓝 0))
    (hp : ∀ᶠ i in l, Products (f i) Y (g i)) : Products X Y Z := by
  intro U x y hx hy
  refine Part.mem_iff_cost.mpr fun {_} a => nonpos_iff_eq_zero.mp ?_
  have ht := hf.add hg
  rw [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [hp] with i hi
  refine (Part.cost_triangle _ (g i).part _).trans (add_le_add ?_ le_rfl)
  refine le_trans ?_ (cost_le_h _ (X.part.res a hx))
  refine cost_mono ?_
  intro V b hb
  rw [← Pre.res_comp,res_cls] at hb ⊢
  exact hi hb (hy.pull _)

end Products
end

section Binary

private theorem binary (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

private def code : Bool ≃ ZMod 2 :=
  Fintype.equivOfCardEq (by simp [ZMod.card])

variable {X : Subobject (q.W (ZMod 2))}

namespace Products

/-- Interpolate any bit label determined on a subset by a finite list
of passing bit labels, by cases on each label in turn. -/
private theorem interpolate (h : Products X X X)
    (x : B.X U → ZMod 2) {ι : Type*} (g : ι → B.L U (ZMod 2))
    (hg : ∀ i, Passes X (g i)) (s : Finset ι)
    (t : Set (B.X U))
    (hd : ∀ u ∈ t, ∀ v ∈ t, (∀ i ∈ s, g i u = g i v) → x u = x v) :
    ∃ z : B.L U (ZMod 2), Passes X z ∧ ∀ u ∈ t, z u = x u := by
  classical
  induction s using Finset.induction generalizing t with
  | empty =>
    rcases t.eq_empty_or_nonempty with rfl|⟨v,hv⟩
    · exact ⟨_,.const 0,by simp⟩
    · exact ⟨_,.const (x v), fun u hu => hd v hv u hu (by simp)⟩
  | insert i s _ ih =>
    have h' a := ih {u | u ∈ t ∧ g i u = a}
      (fun u hu v hv he => hd u hu.1 v hv.1 (by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact hu.2.trans hv.2.symm
        · exact he _ hj))
    obtain ⟨z,hz,ez⟩ := h' 0
    obtain ⟨w,hw,ew⟩ := h' 1
    refine ⟨z + g i * (w-z), hz.add (h (hg i) (hw.sub hz)), ?_⟩
    intro u hu
    change z u + g i u * (w u - z u) = _
    rcases binary (g i u) with e|e
    · rw [e,zero_mul,add_zero]; exact ez _ ⟨hu,e⟩
    · rw [e,one_mul,add_sub_cancel]; exact ew _ ⟨hu,e⟩

private theorem saturated (h : Products X X X) (x : B.L U Bool)
    (hd : ∀ u v, (∀ g : B.L U Bool, Passes X (g.map code) → g u = g v) → x u = x v) :
    Passes X (x.map code) := by
  let g (i : {y : B.L U Bool // Passes X (y.map code)}) := i.val.map code
  obtain ⟨s,hs⟩ := finite_depends g (x.map code) (fun u v he => congrArg code
    (hd _ _ (fun _ hy => code.injective (he ⟨_,hy⟩))))
  obtain ⟨z,hz,ez⟩ := interpolate h _ g (fun i => i.property) s Set.univ
    (fun u _ v _ => hs u v)
  have e : z = x.map code := LocallyConstant.ext fun _ => ez _ trivial
  exact e ▸ hz

/-- A multiplicatively closed subgroup is a privacy. -/
theorem exists_privacy (h : Products X X X) :
    ∃ p : B.Privacy, q ≤ p ∧ p.group q (ZMod 2) = X := by
  let p : B.Privacy := {
    bit := fun x => Passes X (x.map code)
    saturated := saturated h
    bit_pull := fun a _ hx => hx.pull a
    bit_quiet := fun hu _ => Passes.of_read (read_quiet q hu _)
    bit_close := fun x hx => Part.mem_iff_cost.mpr fun {_} a => by
      by_contra hn
      obtain ⟨W,b,hl,hb⟩ := hx a _ (pos_iff_ne_zero.mpr hn)
      exact hl.not_ge (cost_le b (by rw [← Pre.res_comp,res_cls]; exact hb))
  }
  have hle : q ≤ p := fun _ _ hx => Passes.of_read ((bit_iff.mp hx).map _)
  refine ⟨p,hle, subobject_ext ?_⟩
  intro V x
  rw [cls_group_iff hle,← read_map_iff code.symm.injective,← bit_iff]
  change Passes X ((x.map code.symm).map code) ↔ Passes X x
  rw [show (x.map code.symm).map code = x by ext; simp]

end Products
end Binary

end BSD.Probe.Stone.Privacy

end OAI.NumberTheory.BirchSwinnertonDyer
