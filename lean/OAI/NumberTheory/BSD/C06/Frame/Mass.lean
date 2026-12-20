module

public import OAI.NumberTheory.BSD.C06.Frame.Locality
public import OAI.NumberTheory.BSD.C06.Frame.Leaves

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.HeckeWeil.AR MeasureTheory

namespace OAI.NumberTheory.BSD.C06.Frame

open Copy

variable {E : Geo} {C : Stage} {s : Scope} {L N : LexMod (widthChart E s) C}
variable {ι κ γ : Type} [Finite ι] [Finite κ] [Finite γ]

/-! ## Row action meets cut -/

lemma Row.natural (r : Row ι) (f : L.Hom N) (U V) :
    f.eval V ∘ₒ r.arrow L U V = r.arrow N U V ∘ₒ Copy.arrow ι (f.eval U) :=
  row_square_iff.mpr fun _ => f.naturality_act ..

lemma Row.len_epi {r : Row ι} {U} (h : r.Epi L U (U + r.D)) :
    len (r.ker L U) = size ι * (L.eval U).vol - (L.eval (U + r.D)).vol := by
  have e := (r.arrow L U (U+r.D)).len_map (dup ι ⊤)
  rw [gap_eq, len_dup, dup_top, Hom.map_top, Hom.range_eq_top.mpr h.surjective,
      top_inf_eq] at e
  rw [eq_sub_iff_add_eq, add_comm]
  exact eq_sub_iff_add_eq.mp e

lemma Row.len_inter {r : Row ι} {U} {X : L.Cut}
    (h : r.Epi X.sub U (U + r.D)) :
    len (r.ker L U ⊓ dup ι (X.eval U)) =
    size ι * len (X.eval U) - len (X.eval (U + r.D)) := by
  have range (V) : (X.incl.eval V).range = X.eval V := Cut.range_incl _
  have e := congrArg Hom.range (r.natural X.incl U (U + r.D))
  rw [Hom.range_comp, Hom.range_comp, Copy.range_arrow, Hom.range_eq_top.mpr h.surjective,
     Hom.map_top, range, range] at e
  rw [inf_comm, e, Hom.len_map, gap_eq, len_dup, sub_sub_cancel]
  rfl

lemma Row.ker_left (r : Row ι) (L : LexMod (widthChart E s) C) (U) :
    left κ (r.ker L U) =
      (groupIso (Equiv.refl (ι × κ)) (L.eval U)).hom.comap
        (r.ker (copies κ L) U) := by
  let V := U + r.D
  ext x
  let y := groupIso (Equiv.refl (ι × κ)) (L.eval U) x
  rw [mem_left]
  change _ ↔ y ∈ (r.arrow (copies κ L) U V).ker
  rw [Hom.mem_ker]
  have eq (j : κ) :
      r.arrow (copies κ L) U V y j = r.arrow L U V (col ι _ j x) :=
    DFunLike.congr_fun (r.natural (LexMod.piEval _ j) U V) y
  exact ⟨fun h => funext fun j => (eq j).trans (Hom.mem_ker.mp (h j)),
    fun h j => Hom.mem_ker.mpr ((eq j).symm.trans (congrFun h j))⟩

lemma Row.len_meet {r : Row ι} {U} {X : (copies κ L).Cut}
    (h : r.Epi X.sub U (U + r.D)) :
    len (meet (r.ker L U) (X.eval U)) =
    size ι * len (X.eval U) - len (X.eval (U + r.D)) := by
  rw [meet, r.ker_left, right, amp, ← Hom.comap_inf,
    len_comap_bijective (groupIso _ _).bijective]
  exact len_inter h

lemma exists_amp_cut [C.Full] (X : (copies ι L).Cut) (e : γ × ι ≃ κ) :
    ∃ Y : (copies κ L).Cut, ∀ W, Y.eval W = amp e (X.eval W) := by
  let pick (j : γ) : (copies κ L).Hom (copies ι L) :=
    .pi fun i => LexMod.piEval _ (e (j,i))
  refine ⟨⨅ j, (pick j).comap X, fun W => ?_⟩
  rw [LexMod.Cut.iInf_eval]
  exact le_antisymm
    (fun _ hx => mem_amp.mpr fun j => iInf_le (fun j => ((pick j).comap X).eval W) j hx)
    (le_iInf fun j _ hx => mem_amp.mp hx j)

/-- Two properties of Lex cuts for fusion. -/
class CutLaw : Prop where
  pd {C : Stage} [C.Full] {E : Geo} {s}
      {L : LexMod (widthChart E s) C}
      (X : L.Cut) (p : EP.Poly) (r : ℝ) (W : Width) :
    (∀ V, Valid s V → len (X.eval V) = r * p (winW s W V)) →
      X.GoodPD
  join {C : Stage} [C.Full] {E : Geo} {s}
      {L : LexMod (widthChart E s) C} (X Y : L.Cut) :
    (X ⊓ Y).GoodPD →
    ∀ W, Valid s W → (X ⊔ Y).eval W = X.eval W ⊔ Y.eval W

/-! ## Fusion setting -/

namespace Playground

open Fusion Pattern AG

variable {σ : Type}
variable (b : Pattern σ) {M : LexMod (widthChart E b.scope) C}
variable [stage.GradeAPI]

/-- Locally given by a Lex cut in this window. -/
def Shows {t W} (S : Fam M.eval ι) (h : Tail b.scope t W)
    (X : (copies ι (h.window M)).Cut) : Prop :=
  ∀ V, Valid t V → X.eval V = S (winW t W V)

/-- Regular in every window at a joint tail. -/
def Regular (u : Pattern σ) (S : Fam M.eval ι) : Prop :=
  u ≤ b →
  ∀ (t : Scope) (_ : Disjoint u.scope t) (W : Width)
    (h : Tail b.scope (u.scope ∪ t) W),
    ∃ X, Shows b S h.right X

variable (M)
variable [GoodCompact]

def game (μ : Measure (Good σ)) [IsFiniteMeasure μ] :
    Data σ (Good σ) M.eval where
  tail u W := u ≤ b ∧ Tail b.scope u.scope W
  m W f := tilt μ f b W
  reg u S := Regular b u S

variable {b M} {μ : Measure (Good σ)} [IsFiniteMeasure μ]
variable {S : Fam M.eval ι} {T : Fam M.eval κ} {u v : Pattern σ}
variable {f g : Coin (Good σ)}
variable [C.Full] [CutLaw]

lemma Shows.pd (hu : u ≤ b)
    (rank : (game b M μ).Has u S f)
    {t : Scope} (d : Disjoint u.scope t) {W} (h : Tail b.scope (u.scope ∪ t) W)
    {X} (x : Shows b S h.right X) : X.GoodPD :=
  CutLaw.pd X (tilt μ f b) (size ι) W fun V hv => by
    rw [x V hv]
    exact rank _ ⟨hu,h.win d hv⟩

lemma stable : (game b M μ).Stable where
  anti le tail := by
    exact ⟨le.trans tail.1,tail.2.mono (scope_mono le)⟩
  modular _ _ _ := tilt_modular ..
  regular {ι κ} _ _ {u v S T f g} dj a c rank := by
    have aux (hu : u ∪ v ≤ b) (t : Scope) (d : Disjoint (u ∪ v).scope t)
        (W) (h : Tail b.scope ((u ∪ v).scope ∪ t) W) :
        (∃ X, Shows b (cap S T) h.right X) ∧ (∃ Y, Shows b (cup S T) h.right Y) := by
      have u₁ := le_union_left dj
      have v₁ := le_union_right dj
      obtain ⟨X,x⟩ := a.reg (u₁.trans hu) t (d.mono_left (scope_mono u₁)) W
        (h.mono (Finset.union_subset_union (scope_mono u₁) (Finset.Subset.refl _)))
      obtain ⟨Y,y⟩ := c.reg (v₁.trans hu) t (d.mono_left (scope_mono v₁)) W
        (h.mono (Finset.union_subset_union (scope_mono v₁) (Finset.Subset.refl _)))
      obtain ⟨P,eP⟩ := exists_amp_cut X (Equiv.prodComm κ ι)
      obtain ⟨Q,eQ⟩ := exists_amp_cut Y (Equiv.refl (ι × κ))
      have meetOK : Shows b (cap S T) h.right (P ⊓ Q) := by
        intro V hv
        change P.eval V ⊓ Q.eval V = _
        rw [eP,eQ,x V hv,y V hv]
        rfl
      refine ⟨⟨_,meetOK⟩,P ⊔ Q, fun V hv => ?_⟩
      rw [CutLaw.join P Q (meetOK.pd hu rank d h) V hv, eP,eQ,x V hv,y V hv]
      rfl
    exact ⟨fun hu t d W h => (aux hu t d W h).1,
      fun hu t d W h => (aux hu t d W h).2⟩

def TiltOK (M : LexMod (widthChart E b.scope) C) (μ : Measure (Good σ))
    [IsFiniteMeasure μ] : Prop :=
  ∀ W, Valid b.scope W → tilt μ 1 b W = (M.eval W).vol

lemma full (ok : TiltOK M μ) : (game b M μ).Full where
  toStable := stable
  zero _ := tilt_zero ..
  one h := ok _ h.2.valid
  bot := fun _ _ _ _ _ => ⟨⊥,fun _ _ => rfl⟩
  top := fun _ _ _ _ _ => ⟨⊤,fun _ _ => rfl⟩

variable [stage.SetupAPI] [EncodeAPI] [LexCogenAPI]

omit [GoodCompact] [C.Full] [CutLaw] [stage.SetupAPI] [LexCogenAPI] in
/-- Meet calculation at a tail. The regular family on the other side
is given by a Lex cut in the atom's window. -/
lemma len_meet_tail
    {r : Row ι} (hr : r.Universal E u.scope)
    {W} (h : Tail b.scope u.scope W)
    {X} (x : Shows b T h X) (good : X.GoodPD) :
    len (meet (r.ker M W) (T W)) =
      size ι * len (T W) - len (T (W + r.D)) := by
  have e : len (meet (r.ker M (winW u.scope W (dflt u.scope)))
      (T (winW u.scope W (dflt u.scope)))) =
      size ι * len (T (winW u.scope W (dflt u.scope))) -
      len (T (winW u.scope W (dflt u.scope + r.D))) := by
    have hv := dflt_valid h.allDiv
    rw [← h.win_ker M hr.inc.supp, ← x _ hv, ← x _ (hv.add hr.inc)]
    exact Row.len_meet (hr.epi good)
  rwa [winW_dflt, winW_dflt_add _ hr.inc.supp] at e

lemma strong_row (good : M.GoodPD) (ok : TiltOK M μ) [Nonempty ι]
    {r : Row ι} (hr : r.Universal E u.scope)
    (hf : ForRelation f u r.D (size ι)) :
    (game b M μ).Strong u (r.ker M) f := by
  have pos := size_pos ι
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro _ t d W h
    obtain ⟨X,_,x⟩ := hr.window_cut good h d
    exact ⟨X,x⟩
  · rintro W ⟨hu,h⟩
    change _ = _ * tilt μ f b W
    rw [Row.len_epi (hr.epi_tail good h), hf.tilt_single μ pos hr.inc hu h,
        ok W h.valid, ok _ (h.valid.add (hr.inc.mono h.sub))]
  · rintro κ _ v T g d k W ⟨le,h⟩
    rw [scope_union d, Finset.union_comm] at h
    have hu := (le_union_left d).trans le
    have hv := (le_union_right d).trans le
    obtain ⟨X,x⟩ := k.reg hv _ d.symm W h
    have m : ∀ V, Tail b.scope v.scope V → len (T V) = size κ * tilt μ g b V :=
      fun V t => k.has V ⟨hv,t⟩
    change len (meet _ _) = _ * tilt μ (f * g) b W
    rw [len_meet_tail hr h.right x (x.pd hv k.has d.symm h), m _ h.left,
        m _ (h.add d.symm hr.inc), size_prod, mul_comm (size ι) (size κ), mul_assoc,
        hf.tilt_mul μ pos hr.inc hu h.right]
    ring

end Playground

/-- Patternwise length representation on fitting modules. -/
def Tape.Playable {R : RankStage} {A : R.C.Obj} {σ : Type} [GoodCompact]
    (T : Tape E R σ A) (μ : Measure (Good σ)) [IsFiniteMeasure μ] : Prop :=
  ∀ b : Pattern σ, ∃ m : Model E R b.scope A,
    T.Fits b m ∧ Playground.TiltOK m.lex μ

open AG Playground

variable {σ : Type} {R : RankStage} {A : R.C.Obj} {T : Tape E R σ A}

namespace Tape

variable [GoodCompact] {μ : Measure (Good σ)} [IsFiniteMeasure μ]

lemma Playable.realizes (h : T.Playable μ) : T.Realizes := by
  intro b
  obtain ⟨m,m₁,_⟩ := h b
  exact ⟨m,m₁⟩

variable [stage.GradeAPI] [stage.SetupAPI] [EncodeAPI] [LexCogenAPI]
  [CutLaw] [Locality] [MarkAPI]

theorem Playable.len (h : T.Playable μ)
    {b : Pattern σ} {S : Cuts ι A} {f}
    (g : T.atoms.Gen b S f) :
    len S = size ι * Coin.mass μ f := by
  obtain ⟨m,hm,ok⟩ := h b
  rw [← tilt_dflt μ f b]
  refine T.atoms.len_of_fusion (full ok)
    ⟨le_refl b,tail_dflt b.allDiv (Finset.Subset.refl _)⟩ m.point.symm ?_ g
  rintro κ _ _ u _ k ⟨n,r,hn,hr,hk,rfl⟩ hu
  refine ⟨_,strong_row m.pd ok hr hk,?_⟩
  rw [← (hm.mono hu).kernel_of_sub hn (Pattern.scope_mono hu) hr.toOk,
      Model.kernel, ← Hom.comp_comap, ← arrow_comp]
  simp
  rfl

theorem Playable.volume (h : T.Playable μ) : A.vol = μ.real Set.univ := by
  have e := h.len .top
  rw [← dup_top, len_dup, Coin.mass_one] at e
  exact mul_left_cancel₀ (size_pos Unit).ne' e

variable [WProp] [LexPSD]

theorem Playable.exists_readingLaw [Countable σ] (h : T.Playable μ) :
    ∃ x, T.atoms.ReadingLaw x ∧ x.mass = μ :=
  T.atoms.exists_readingLaw h.realizes.rich μ h.volume (fun g => h.len g)

end Tape

/-- Label existence from length representation. -/
class Played [GoodCompact] : Prop where
  witness {E : Geo} {σ : Type} [Countable σ] {R : RankStage} {A : R.C.Obj}
      {T : Tape E R σ A} {μ : Measure (Good σ)} [IsFiniteMeasure μ] :
    T.Playable μ → ∃ x, T.atoms.ReadingLaw x ∧ x.mass = μ

theorem played [GoodCompact] [WProp] [stage.GradeAPI] [stage.SetupAPI]
    [EncodeAPI] [LexCogenAPI] [CutLaw] [Locality] [MarkAPI] [LexPSD] :
    Played where
  witness := Tape.Playable.exists_readingLaw

end OAI.NumberTheory.BSD.C06.Frame
