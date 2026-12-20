module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Join
public import OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso

/-!
# Morphisms respecting padding

`SoundSplit` records typing and splitting together with the ancillary assumptions
of apartness and well-behaved tail.

Defines `PadGrid.Stable` and subquotients.
Both associativity and left/right naturality of pad multiplication can be
proved by embedding in, or covering by, an existing padding system.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.PadGrid

open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} [C.Tensor] {k : Kinds}

section

variable (W : PadGrid T C) (s : Shape k) (rw : Bool) (p : Finset ℕ)
  (Y : PadGrid T C)

structure SoundSplit : Prop extends W.Split s rw p Y where
  apart : s.Apart (k.coord p)
  typed {a} : a ⊆ p → (W.grid a).Typed ((s + k.coord a).dom rw)
  tail : Y.Split (0 : Shape k) rw p Y
  tail_typed {a} : a ⊆ p → (Y.grid a).Typed ((k.coord a).dom rw)

structure Ready : Prop where
  typed {a} : a ⊆ p → (W.grid a).Typed ((s + k.coord a).dom rw)
  on {a b F G A B} : Join s rw p a b F G A B →
    (W.mul a b F G A B :ₒ (W.grid a).X F A * (Y.grid b).X G B ⟶
      (W.grid (a ∪ b)).X (F ∪ G) (A + B))
  iso {a b F G A B} : Join s rw p a b F G A B → (W.mul a b F G A B).Iso

structure Hom (Z : PadGrid T C) (f : Finset ℕ → Face → HMat ℕ → C.Arr) : Prop where
  hom {a} : a ⊆ p → (W.grid a).Hom ((s + k.coord a).dom rw) (Z.grid a) (f a)
  comm {a b F G A B} : Join s rw p a b F G A B →
    f (a ∪ b) (F ∪ G) (A+B) ⊚ W.mul a b F G A B =
      Z.mul a b F G A B ⊚ f a F A * ((Y.grid b).X G B).id

end

variable {W Z Y : PadGrid T C} {s : Shape k} {rw : Bool} {p : Finset ℕ}
  {a b c : Finset ℕ} {F G H : Face} {A B D : HMat ℕ}
  {f : Finset ℕ → Face → HMat ℕ → C.Arr}

theorem SoundSplit.ready (h : W.SoundSplit s rw p Y) : W.Ready s rw p Y where
  typed := h.typed
  on := h.on
  iso := h.iso

/-! ### The two triple products -/

def tripleLeft (W Y : PadGrid T C) (_ : Triple s rw p a b c F G H A B D) : C.Arr :=
  W.mul (a ∪ b) c (F ∪ G) H (A+B) D ⊚ W.mul a b F G A B * ((Y.grid c).X H D).id

def tripleRight (W Y : PadGrid T C) (_ : Triple s rw p a b c F G H A B D) : C.Arr :=
  W.mul a (b ∪ c) F (G ∪ H) A (B+D) ⊚ ((W.grid a).X F A).id * Y.mul b c G H B D

theorem Split.triple_eq (h : W.Split s rw p Y) (t : Triple s rw p a b c F G H A B D) :
    W.tripleLeft Y t = W.tripleRight Y t :=
  h.triple t

section Triple

variable (d : s.Apart (k.coord p)) (y : Y.Split (0 : Shape k) rw p Y)
  (t : Triple s rw p a b c F G H A B D)

include d in
theorem Ready.tripleLeft (w : W.Ready s rw p Y) :
    W.tripleLeft Y t :ₒ
      (W.grid a).X F A * (Y.grid b).X G B * (Y.grid c).X H D ⟶
      (W.grid (a ∪ b ∪ c)).X (F ∪ G ∪ H) (A+B+D) := by
  have := w.on (t.left₂ d)
  have := w.on t.left₁
  unfold PadGrid.tripleLeft
  wt

include y in
theorem Ready.tripleRight (w : W.Ready s rw p Y) :
    W.tripleRight Y t :ₒ
      (W.grid a).X F A * (Y.grid b).X G B * (Y.grid c).X H D ⟶
      (W.grid (a ∪ b ∪ c)).X (F ∪ G ∪ H) (A+B+D) := by
  have := w.on t.right₂
  have := y.on t.right₁
  rw [Finset.union_assoc, Finset.union_assoc F, add_assoc, mul_assoc]
  unfold PadGrid.tripleRight
  wt

include d in
theorem Hom.tripleLeft (h : W.Hom s rw p Y Z f) (w : W.Ready s rw p Y) (z : Z.Ready s rw p Y) :
    f (a ∪ b ∪ c) (F ∪ G ∪ H) (A+B+D) ⊚ W.tripleLeft Y t =
      Z.tripleLeft Y t ⊚ f a F A * ((Y.grid b).X G B).id * ((Y.grid c).X H D).id := by
  have := w.on t.left₁
  have := z.on t.left₁
  have := (h.hom t.ha).on t.hF.node t.hA
  have := (h.hom t.left₁.sub).on (t.left₁.node d) t.left₁.valid
  unfold PadGrid.tripleLeft
  rwₒ [← Arr.comp_assoc, h.comm (t.left₂ d), Arr.comp_assoc, ← Arr.comp_mul_id,
    h.comm t.left₁, Arr.comp_mul_id, ← Arr.comp_assoc]

include y in
theorem Hom.tripleRight (h : W.Hom s rw p Y Z f) :
    f (a ∪ b ∪ c) (F ∪ G ∪ H) (A+B+D) ⊚ W.tripleRight Y t =
      Z.tripleRight Y t ⊚ f a F A * ((Y.grid b).X G B).id * ((Y.grid c).X H D).id := by
  have := y.on t.right₁
  have := (h.hom t.ha).on t.hF.node t.hA
  unfold PadGrid.tripleRight
  rwₒ [Finset.union_assoc, Finset.union_assoc F, add_assoc, mul_assoc, ← Ob.id_mul,
    ← Arr.comp_assoc, h.comm t.right₂, Arr.comp_assoc, Arr.comp_assoc,
    ← Arr.comp_mul_comp, ← Arr.comp_mul_comp, Arr.comp_id, Arr.id_comp, Arr.id_comp, Arr.comp_id]

end Triple

/-! ### Reflection -/

theorem Ready.on_flip (w : W.Ready s rw p Y) (j : Join s rw p a b F G A B) :
    W.mul a b F G A B :ₒ (W.grid a).X F A * (Y.grid b).X G B ⟶
      (W.grid (a ∪ b)).X (G ∪ F) (B+A) := by
  rw [Finset.union_comm G, add_comm B]
  exact w.on j

namespace Hom

variable (h : W.Hom s rw p Y Z f)
include h

theorem comm_flip (j : Join s rw p a b F G A B) :
    f (a ∪ b) (G ∪ F) (B+A) ⊚ W.mul a b F G A B =
      Z.mul a b F G A B ⊚ f a F A * ((Y.grid b).X G B).id := by
  rw [Finset.union_comm G, add_comm B]
  exact h.comm j

omit h [C.Tensor] in
private theorem id_on (X : C.Ob) : X.id :ₒ X ⟶ X := by wt

theorem back (w : W.Ready s rw p Y) (z : Z.SoundSplit s rw p Y)
    (mono : ∀ ⦃a F A⦄, a ⊆ p → (s + k.coord a).Node F → (s + k.coord a).Valid rw A →
      (f a F A).Mono) :
    W.SoundSplit s rw p Y where
  apart := z.apart
  typed := w.typed
  tail := z.tail
  tail_typed := z.tail_typed
  left {a b F A} ha hb e hf va := by
    refine ⟨?_, fun hg vb => w.iso (.left ha hb e hf va hg vb)⟩
    have sub := Finset.union_subset ha hb
    have d := z.apart.pad_freeze_left ha hb e hf va
    have cl := (k.coord b).dom_closed rw
    have y := z.tail_typed hb
    refine ((h.hom sub).freeze d).cancel_mono cl ((w.typed sub).freeze d)
      (fun _ _ hg vb => mono sub (d.node hg) (d.valid vb))
      (fun _ _ hg vb => w.on (.left ha hb e hf va hg vb)) ?_
    exact ((z.left ha hb e hf va).toHom.comp
      ((Grid.Hom.id y).tensorLeft cl y y ((h.hom ha).on hf.node va))).congr cl
        (fun _ _ hg vb => (h.comm (.left ha hb e hf va hg vb)).symm)
  right {a b G B} ha hb e hg vb := by
    refine ⟨?_, fun hf va => w.iso (.right ha hb e hg vb hf va)⟩
    have sub := Finset.union_subset ha hb
    have d := z.apart.pad_freeze_right ha hb e hg vb
    have cl := (s + k.coord a).dom_closed rw
    refine ((h.hom sub).freeze d).cancel_mono cl ((w.typed sub).freeze d)
      (fun _ _ hf va => mono sub (d.node hf) (d.valid va))
      (fun _ _ hf va => w.on_flip (.right ha hb e hg vb hf va)) ?_
    exact ((z.right ha hb e hg vb).toHom.comp
      ((h.hom ha).tensorRight cl (w.typed ha) (z.typed ha) (id_on _))).congr cl
        (fun _ _ hf va => (h.comm_flip (.right ha hb e hg vb hf va)).symm)
  assoc {a b c F G H A B D} ha hb hc ab ac bc hf hg hi va vb vc := by
    have t : Triple s rw p a b c F G H A B D :=
      ⟨ha, hb, hc, ab, ac, bc, hf, hg, hi, va, vb, vc⟩
    have := w.tripleLeft z.apart t
    have := w.tripleRight z.tail t
    have j := t.left₂ z.apart
    have := (h.hom j.sub).on (j.node z.apart) j.valid
    change W.tripleLeft Y t = W.tripleRight Y t
    apply (mono j.sub (j.node z.apart) j.valid).cancel (by wt) (by wt)
    rw [h.tripleLeft z.apart t w z.ready, h.tripleRight z.tail t, z.triple_eq]

theorem forward [C.Biexact] (w : W.SoundSplit s rw p Y) (z : Z.Ready s rw p Y)
    (epi : ∀ ⦃a F A⦄, a ⊆ p → (s + k.coord a).Node F → (s + k.coord a).Valid rw A →
      (f a F A).Epi) :
    Z.SoundSplit s rw p Y where
  apart := w.apart
  typed := z.typed
  tail := w.tail
  tail_typed := w.tail_typed
  left {a b F A} ha hb e hf va := by
    refine ⟨?_, fun hg vb => z.iso (.left ha hb e hf va hg vb)⟩
    have sub := Finset.union_subset ha hb
    have d := w.apart.pad_freeze_left ha hb e hf va
    have cl := (k.coord b).dom_closed rw
    have y := w.tail_typed hb
    refine ((Grid.Hom.id y).tensorLeft cl y y ((h.hom ha).on hf.node va)).cancel_epi
      (y.tensorLeft _) (fun _ _ _ _ => (epi ha hf.node va).mul (Ob.epi_id _))
      (fun _ _ hg vb => z.on (.left ha hb e hf va hg vb)) ?_
    exact (((h.hom sub).freeze d).comp (w.left ha hb e hf va).toHom).congr cl
      (fun _ _ hg vb => h.comm (.left ha hb e hf va hg vb))
  right {a b G B} ha hb e hg vb := by
    refine ⟨?_, fun hf va => z.iso (.right ha hb e hg vb hf va)⟩
    have sub := Finset.union_subset ha hb
    have d := w.apart.pad_freeze_right ha hb e hg vb
    have cl := (s + k.coord a).dom_closed rw
    refine ((h.hom ha).tensorRight cl (w.typed ha) (z.typed ha) (id_on _)).cancel_epi
      ((z.typed ha).tensorRight _) (fun _ _ hf va => (epi ha hf va).mul (Ob.epi_id _))
      (fun _ _ hf va => z.on_flip (.right ha hb e hg vb hf va)) ?_
    exact (((h.hom sub).freeze d).comp (w.right ha hb e hg vb).toHom).congr cl
      (fun _ _ hf va => h.comm_flip (.right ha hb e hg vb hf va))
  assoc {a b c F G H A B D} ha hb hc ab ac bc hf hg hi va vb vc := by
    have t : Triple s rw p a b c F G H A B D :=
      ⟨ha, hb, hc, ab, ac, bc, hf, hg, hi, va, vb, vc⟩
    have := z.tripleLeft w.apart t
    have := z.tripleRight w.tail t
    have := (h.hom ha).on hf.node va
    change Z.tripleLeft Y t = Z.tripleRight Y t
    have e := ((epi ha hf.node va).mul (((Y.grid b).X G B).epi_id)).mul
      (((Y.grid c).X H D).epi_id)
    apply e.cancel (by wt) (by wt)
    rw [← h.tripleLeft w.apart t w.ready z, ← h.tripleRight w.tail t, w.triple_eq]

end Hom

/-! ### Stable cuts -/

variable [C.Rectangle]

def Match (W Y : PadGrid T C) (U : Finset ℕ → Face → HMat ℕ → C.Cut)
    (a b : Finset ℕ) (F G : Face) (A B : HMat ℕ) : Prop :=
  (W.mul a b F G A B).map (U a F A * ((Y.grid b).X G B).full) =
    U (a ∪ b) (F ∪ G) (A+B)

structure Stable (W : PadGrid T C) (s : Shape k) (rw : Bool) (p : Finset ℕ)
    (Y : PadGrid T C) (U : Finset ℕ → Face → HMat ℕ → C.Cut) : Prop where
  stable {a : Finset ℕ} : a ⊆ p → (W.grid a).Stable ((s + k.coord a).dom rw) (U a)
  match_eq {a b : Finset ℕ} {F G : Face} {A B : HMat ℕ} : Join s rw p a b F G A B →
    (W.mul a b F G A B).map (U a F A * ((Y.grid b).X G B).full) =
      U (a ∪ b) (F ∪ G) (A+B)

variable {U V : Finset ℕ → Face → HMat ℕ → C.Cut}

theorem Stable.comap_eq (u : W.Stable s rw p Y U) (w : W.Split s rw p Y)
    (j : Join s rw p a b F G A B) :
    (W.mul a b F G A B).comap (U (a ∪ b) (F ∪ G) (A+B)) =
      U a F A * ((Y.grid b).X G B).full := by
  have := (u.stable j.ha).le j.hF j.hA
  have := w.on j
  rwₒ [← u.match_eq j, (w.iso j).mono.comap_map]


theorem Hom.comap [C.FlatRects] (h : W.Hom s rw p Y Z f)
    (w : W.SoundSplit s rw p Y) (z : Z.Split s rw p Y) (u : Z.Stable s rw p Y U) :
    W.Stable s rw p Y (fun a F A => (f a F A).comap (U a F A)) where
  stable ha := (h.hom ha).comap (Shape.dom_closed ..) (w.typed ha) (u.stable ha)
  match_eq j := by
    have := (u.stable j.ha).le j.hF j.hA
    have := (h.hom j.ha).on j.hF j.hA
    have := (h.hom j.sub).on (j.node w.apart) j.valid
    have := w.on j
    have := z.on j
    rwₒ [← Arr.comap_mul_id, ← u.comap_eq z j, ← Arr.comap_comp,
      ← h.comm j, Arr.comap_comp, (w.iso j).epi.map_comap]

/-! ### Subobjects and quotients -/

variable [C.Ab]

def sub (W Y : PadGrid T C) (U : Finset ℕ → Face → HMat ℕ → C.Cut) : PadGrid T C where
  grid a := (W.grid a).sub (U a)
  mul a b F G A B :=
    (W.mul a b F G A B ⊚ (W.grid a).incl (U a) F A * ((Y.grid b).X G B).id).into
      ((W.grid (a ∪ b)).incl (U (a ∪ b)) (F ∪ G) (A+B))

def quot (W Y : PadGrid T C) (U : Finset ℕ → Face → HMat ℕ → C.Cut) : PadGrid T C where
  grid a := (W.grid a).quot (U a)
  mul a b F G A B :=
    ((W.grid (a ∪ b)).proj (U (a ∪ b)) (F ∪ G) (A+B) ⊚ W.mul a b F G A B).outOf
      ((W.grid a).proj (U a) F A * ((Y.grid b).X G B).id)

omit [C.Rectangle] in
@[simp] theorem sub_grid (W Y : PadGrid T C) (U) (a) :
    (W.sub Y U).grid a = (W.grid a).sub (U a) := rfl

omit [C.Rectangle] in
@[simp] theorem quot_grid (W Y : PadGrid T C) (U) (a) :
    (W.quot Y U).grid a = (W.grid a).quot (U a) := rfl

variable (w : W.SoundSplit s rw p Y) (u : W.Stable s rw p Y U)

namespace Stable

include w u

private theorem incl_im (j : Join s rw p a b F G A B) :
    (W.mul a b F G A B ⊚ (W.grid a).incl (U a) F A * ((Y.grid b).X G B).id).im =
      ((W.grid (a ∪ b)).incl (U (a ∪ b)) (F ∪ G) (A+B)).im := by
  rw [Arr.im_comp, Arr.im_mul, Ob.im_id, Grid.incl, Grid.incl,
    Ob.im_incl ((u.stable j.ha).le j.hF j.hA),
    Ob.im_incl ((u.stable j.sub).le (j.node w.apart) j.valid), u.match_eq j]

theorem incl : (W.sub Y U).Hom s rw p Y W (fun a => (W.grid a).incl (U a)) where
  hom ha := (u.stable ha).incl (w.typed ha)
  comm j := Arr.comp_into (Grid.incl_mono ..)
    (by have := w.on j; unfold Grid.incl; wt) (u.incl_im w j).le

private theorem ready_sub [C.Biexact] : (W.sub Y U).Ready s rw p Y where
  typed ha := (w.typed ha).sub _
  on j := by
    have := w.on j
    simp only [PadGrid.sub, Grid.sub_X, Grid.incl]
    wt
  iso j := by
    have := w.on j
    exact Arr.iso_into
      ((w.iso j).mono.comp (Arr.Mono.mul (Grid.incl_mono ..) (Ob.mono_id _))
        (by unfold Grid.incl; wt))
      (Grid.incl_mono ..) (by unfold Grid.incl; wt) (u.incl_im w j)

variable [C.Biexact]

private theorem proj_ker (j : Join s rw p a b F G A B) :
    ((W.grid (a ∪ b)).proj (U (a ∪ b)) (F ∪ G) (A+B) ⊚ W.mul a b F G A B).ker =
      ((W.grid a).proj (U a) F A * ((Y.grid b).X G B).id).ker := by
  have := w.on j
  rwₒ [Grid.proj, Grid.proj, Arr.ker_comp, Arr.ker_mul_id,
    Ob.ker_proj ((u.stable j.ha).le j.hF j.hA),
    Ob.ker_proj ((u.stable j.sub).le (j.node w.apart) j.valid),
    u.comap_eq w.toSplit j]

theorem proj : W.Hom s rw p Y (W.quot Y U) (fun a => (W.grid a).proj (U a)) where
  hom ha := (u.stable ha).proj (w.typed ha)
  comm j := (Arr.outOf_comp (Arr.Epi.mul (Grid.proj_epi ..) (Ob.epi_id _))
    (by have := w.on j; unfold Grid.proj; wt) (u.proj_ker w j).ge).symm

private theorem ready_quot : (W.quot Y U).Ready s rw p Y where
  typed ha := (w.typed ha).quot _
  on j := by
    have := w.on j
    simp only [PadGrid.quot, Grid.quot_X, Grid.proj]
    wt
  iso j := by
    have := w.on j
    exact Arr.iso_outOf
      ((Grid.proj_epi ..).comp (w.iso j).epi (by unfold Grid.proj; wt))
      (Arr.Epi.mul (Grid.proj_epi ..) (Ob.epi_id _))
      (by unfold Grid.proj; wt) (u.proj_ker w j)

end Stable

variable [C.Biexact]
include w u

theorem SoundSplit.sub : (W.sub Y U).SoundSplit s rw p Y :=
  (u.incl w).back (u.ready_sub w) w (fun _ _ _ _ _ _ => Grid.incl_mono ..)

theorem SoundSplit.quot : (W.quot Y U).SoundSplit s rw p Y :=
  (u.proj w).forward w (u.ready_quot w) (fun _ _ _ _ _ _ => Grid.proj_epi ..)

theorem Stable.comap_incl (v : W.Stable s rw p Y V) :
    (W.sub Y U).Stable s rw p Y
      (fun a F A => ((W.grid a).incl (U a) F A).comap (V a F A)) :=
  (u.incl w).comap (w.sub u) w.toSplit v

end OAI.NumberTheory.BSD.RADCOM.C05.PadGrid
