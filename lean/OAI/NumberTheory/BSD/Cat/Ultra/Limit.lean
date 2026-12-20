module
public import Mathlib.Logic.Small.Basic
public import OAI.NumberTheory.BSD.Cat.Ultra.Exact
public import OAI.NumberTheory.BSD.C04.RLim.Basic

/-!
# Limits along links
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport
open Obj

variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D}
variable {X Y Z : ∀ i, (C i).Obj} {x y z : D.Obj}

open HeckeWeil.AR Filter
open scoped Topology

variable {u : Ultrafilter ι} {s : ι → ℝ}

namespace Limit

variable (h : P.Limit u s)
include h

theorem tendsto_obj (hX : P.adm X) :
    Tendsto (fun i => s i * (X i).vol) u (𝓝 (P.obj hX).vol) :=
  h.tendsto_vol (P.root hX)

theorem bounded (hX : P.adm X) :
    ∃ r : ℝ, ∀ᶠ i in (u : Filter ι), s i * (X i).vol ≤ r := by
  refine ⟨(P.obj hX).vol + 1, ?_⟩
  exact (h.tendsto_obj hX).eventually (ge_mem_nhds (lt_add_one _))

variable [P.Exact]
variable {l : P.Link X x} {U V : ∀ i, (X i).Cut} {a b : x.Cut}

theorem tendsto_len (k : l.relCut U a) :
    Tendsto (fun i => s i * len (U i)) u (𝓝 (len a)) := by
  simpa only [Cut.vol_sub] using h.tendsto_vol (l.sub k)

theorem tendsto_gap (k : l.relCut U a) (g : l.relCut V b) :
    Tendsto (fun i => s i * gap (U i) (V i)) u (𝓝 (gap a b)) := by
  simpa only [gap, mul_sub] using (h.tendsto_len k).sub (h.tendsto_len (k.inf g))


theorem tendsto_d1 (k : l.relCut U a) (g : l.relCut V b) :
    Tendsto (fun i => s i * d1 (U i) (V i)) u (𝓝 (d1 a b)) := by
  simpa only [d1, mul_add] using (h.tendsto_gap k g).add (h.tendsto_gap g k)

variable [D.Strict]

theorem le_iff (k : l.relCut U a) (g : l.relCut V b) :
    a ≤ b ↔ Tendsto (fun i => s i * gap (U i) (V i)) u (𝓝 0) := by
  rw [← gap_eq_zero]
  exact ⟨fun e => e ▸ h.tendsto_gap k g, tendsto_nhds_unique (h.tendsto_gap k g)⟩

theorem eq_iff (k : l.relCut U a) (g : l.relCut V b) :
    a = b ↔ Tendsto (fun i => s i * d1 (U i) (V i)) u (𝓝 0) := by
  rw [← d1_eq_zero]
  exact ⟨fun e => e ▸ h.tendsto_d1 k g, tendsto_nhds_unique (h.tendsto_d1 k g)⟩

theorem le (k : l.relCut U a) (g : l.relCut V b)
    (e : ∀ᶠ i in (u : Filter ι), U i ≤ V i) : a ≤ b := by
  apply (h.le_iff k g).mpr
  exact tendsto_const_nhds.congr' (e.mono fun _ h => by simp [gap, inf_eq_left.mpr h])

theorem eq (k : l.relCut U a) (g : l.relCut V b)
    (e : ∀ᶠ i in (u : Filter ι), U i = V i) : a = b :=
  le_antisymm (h.le k g (e.mono fun _ h => h.le)) (h.le g k (e.mono fun _ h => h.ge))

theorem congr (k : l.relCut U a)
    (e : ∀ᶠ i in (u : Filter ι), U i = V i) : l.relCut V a :=
  (h.eq k (l.rel_cut V) e).symm

variable {m : P.Link Y y}
variable {f g : ∀ i, X i ⟶ₒ Y i} {p q : x ⟶ₒ y}

theorem hom_eq (k : l.relHom m f p) (k' : l.relHom m g q)
    (e : ∀ᶠ i in (u : Filter ι), f i = g i) : p = q :=
  k.unique (Link.relHom.of_graph (h.congr k'.graph (e.mono fun _ h => congrArg _ h.symm)))

theorem hom_congr (k : l.relHom m f p)
    (e : ∀ᶠ i in (u : Filter ι), f i = g i) : l.relHom m g p :=
  (h.hom_eq k (l.rel_map m g) e).symm

theorem injective (k : l.relHom m f p)
    (e : ∀ᶠ i in (u : Filter ι), Function.Injective (f i)) : Function.Injective p :=
  Hom.ker_eq_bot.mp (h.eq k.ker l.rel_bot (e.mono fun _ => Hom.ker_eq_bot.mpr))

theorem surjective (k : l.relHom m f p)
    (e : ∀ᶠ i in (u : Filter ι), Function.Surjective (f i)) : Function.Surjective p :=
  Hom.range_eq_top.mp (h.eq k.range m.rel_top (e.mono fun _ => Hom.range_eq_top.mpr))

theorem bijective (k : l.relHom m f p)
    (e : ∀ᶠ i in (u : Filter ι), Function.Bijective (f i)) : Function.Bijective p :=
  ⟨h.injective k (e.mono fun _ h => h.1), h.surjective k (e.mono fun _ h => h.2)⟩

variable (l m)
include l m in
theorem iso_of_eventually
    (e : ∀ᶠ i in (u : Filter ι), Nonempty (X i ≅ₒ Y i)) :
    Nonempty (x ≅ₒ y) := by
  classical
  let f (i) : X i ⟶ₒ Y i := if hi : Nonempty (X i ≅ₒ Y i) then hi.some.hom else 0
  refine ⟨⟨_, h.bijective (l.rel_map m f) (e.mono ?_)⟩⟩
  intro i hi
  rw [show f i = hi.some.hom from dite_eq_left hi]
  exact hi.some.bijective

end Limit

variable [P.Exact]

namespace Ultra
variable (h : P.Ultra u s)
include h

theorem adm_iff :
    P.adm X ↔ ∃ r : ℝ, ∀ᶠ i in (u : Filter ι), s i * (X i).vol ≤ r :=
  ⟨h.bounded, h.adm⟩

theorem adm_of_isBigO (k : P.adm X)
    {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ᶠ i in (u : Filter ι), (Y i).vol ≤ c * (X i).vol) : P.adm Y := by
  obtain ⟨r, hr⟩ := h.bounded k
  apply h.adm
  refine ⟨c * r, (hr.and he).mono ?_⟩
  rintro i ⟨hi, hi'⟩
  refine (mul_le_mul_of_nonneg_left hi' (h.scale_pos i).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi hc

theorem adm_of_vol_le (k : P.adm X)
    (he : ∀ᶠ i in (u : Filter ι), (Y i).vol ≤ (X i).vol) : P.adm Y :=
  h.adm_of_isBigO k zero_le_one (by simpa using he)

theorem adm_of_iso (k : P.adm X)
    (he : ∀ᶠ i in (u : Filter ι), Nonempty (X i ≅ₒ Y i)) : P.adm Y :=
  h.adm_of_vol_le k (he.mono fun _ ⟨e⟩ => e.vol_eq.ge)

theorem exists_patch (l : P.Link X x)
    (f : ∀ i, X i ⟶ₒ Y i)
    (hf : ∀ᶠ i in (u : Filter ι), Function.Bijective (f i))
    (p : x ≅ₒ y) : ∃ m : P.Link Y y, l.relHom m f p.hom := by
  let := h.strict
  obtain ⟨t, ⟨m⟩⟩ := P.has (h.adm_of_iso l.adm (hf.mono fun i hi => ⟨⟨f i, hi⟩⟩))
  let q : x ≅ₒ t := ⟨_, h.bijective (l.rel_map m f) hf⟩
  have g := (m.rel_relink (q.symm.trans p)).hom.comp (l.rel_map m f)
  rw [show (q.symm.trans p).hom ∘ₒ l.map m f = p.hom from
    Hom.ext fun _ => congrArg p (q.symm_apply_apply _)] at g
  exact ⟨_, g⟩

def patch (l : P.Link X x)
    (f : ∀ i, X i ⟶ₒ Y i)
    (hf : ∀ᶠ i in (u : Filter ι), Function.Bijective (f i))
    (p : x ≅ₒ y) : P.Link Y y :=
  (h.exists_patch l f hf p).choose

theorem rel_patch (l : P.Link X x)
    (f : ∀ i, X i ⟶ₒ Y i)
    (hf : ∀ᶠ i in (u : Filter ι), Function.Bijective (f i))
    (p : x ≅ₒ y) : l.relHom (h.patch l f hf p) f p.hom :=
  (h.exists_patch l f hf p).choose_spec

theorem cut_lift (l : P.Link X x) (a : x.Cut) :
    ∃ U, l.relCut U a := h.cut_surj l a

end Ultra

open BSD

def Link.rLim [D.Strict] (l : P.Link X x) (h : P.Ultra u s) :
    RLim u s (fun i => (X i).Cut) x.Cut where
  lim := l.cut
  surj := h.cut_surj l
  lim_inf := l.cut_inf
  lim_sup := l.cut_sup
  tendsto_len U := h.tendsto_len (l.rel_cut U)
  nonneg := .of_forall fun i => (h.scale_pos i).le

/-- Countably incomplete ultrafilters give complete cut lattices,
even if input stages are not full. -/
theorem Ultra.full [UFree u] (h : P.Ultra u s) : D.Full := by
  let := h.strict
  constructor
  intro x
  obtain ⟨X, ⟨l⟩⟩ := h.lift x
  exact (l.rLim h).complete (fun _ _ => rfl)

/-- Boundedness descends through an essentially surjective transport. -/
theorem bounded_of_lift {ι : Type*} {C : ι → Stage} {D : Stage} (P : Transport C D)
    [Small.{1} ι] [∀ i, (C i).Bounded]
    (hlift : ∀ x : D.Obj, ∃ X, Nonempty (P.Link X x)) :
    D.Bounded := by
  choose I W g using fun i => Bounded.skeleton (C := C i)
  let J := {a : ∀ i, I i // P.adm (fun i => W i (a i))}
  let b : Shrink.{1} J ≃ J := (equivShrink J).symm
  let V (j : J) := P.obj j.property
  refine ⟨_, (fun j => V (b j)), fun x => ?_⟩
  obtain ⟨X, ⟨l⟩⟩ := hlift x
  choose a ha using fun i => g i (X i)
  let e i := (ha i).some
  let j : J := ⟨a, P.adm_iso l.adm e⟩
  refine ⟨b.symm j, ?_⟩
  change Nonempty (x ≅ₒ V (b (b.symm j)))
  rw [b.apply_symm_apply]
  exact ⟨l.mapIso (P.root j.property) e⟩

theorem Ultra.stage_bounded (h : P.Ultra u s)
    [Small.{1} ι] [∀ i, (C i).Bounded] : D.Bounded :=
  P.bounded_of_lift h.lift

end OAI.NumberTheory.ShaFiniteness.Stage.Transport
