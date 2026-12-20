module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Operations
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Sim
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Ready
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
import OAI.NumberTheory.BSD.RADCOM.C11.World.Symmetry

/-!
# Grouping simultaneous realizations

A word of grouped probes unfolds to its flattened word; one grouped-letter
mode unfolds to a tuple of modes using a *common* translation parameter at V.
The object attached to such a mode is the tensor of the original objects;
similarly for the packs.

For the entire word, at corresponding columns before and after flattening
we have equality of amplified objects and `Same` of amplified packs. This
is what is needed to transfer the simultaneous realization laws. (The
vertical charts, visibility and correction group by pure reindexing on
columns.)
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Realize
open Sheet C11 Diag Function

universe u
variable {ι : Type u} {U : Ultrafilter ι} {G : QGroup} {P I J : Type}

def groupTranslate (t : P → Z G → P) : (J → P) → Z G → (J → P) :=
  fun p z j => t (p j) z

def toModes (m : WaveMode G ι (J → P)) (j : J) : WaveMode G ι P :=
  m.map id (· j)

def flattenModes (m : I → WaveMode G ι (J → P)) : I × J → WaveMode G ι P :=
  uncurry (toModes ∘ m)

theorem isH_flatten {m : I → WaveMode G ι (J → P)}
    (h : ∀ i, (m i).IsH) (k) : (flattenModes m k).IsH :=
  (WaveCfg.isH_map _ _ _).mpr (h k.1)

variable (U) in
theorem probes_flatten [Zero P] (t : P → Z G → P) (m : I → WaveMode G ι (J → P)) :
    WaveCfg.probes U t (flattenModes m) =
      uncurry (WaveCfg.probes U (groupTranslate t) m) := by
  funext k
  change WaveCfg.effective U t (toModes (m k.1) k.2) =
    WaveCfg.effective U (groupTranslate t) (m k.1) k.2
  cases m k.1 <;> rfl

variable [UPTheory] [Small.{1} ι] {W T D : Coh} [W.Here] [T.Here]
  {F : W.Strong T} {L : Joint U T D} (r : Realize G F L P)
variable [Fintype I] [Fintype J]

variable (J) in
def group : Realize G F L (J → P) where
  blank := r.wordPack (fun _ : J => .blank)
  H p := r.wordPack (fun j => .H (p j))
  V p z := r.wordObj (fun j => .V (p j) z)

theorem obj_group (m : WaveMode G ι (J → P)) :
    (r.group J).obj m = r.wordObj (toModes m) := by
  cases m with
  | blank => exact r.wordPack_tgt (m := fun _ : J => .blank) (fun _ => trivial)
  | H p => exact r.wordPack_tgt (m := fun j => .H (p j)) (fun _ => trivial)
  | V => rfl

theorem pack_group (m : WaveMode G ι (J → P)) :
    (r.group J).pack m = r.wordPack (toModes m) := by
  cases m <;> rfl

variable {r}

-- The nonempty variant needs no law about readiness of the tensor unit.
variable (J) in
theorem Ready.group [Nonempty J] {Φ : CoreAction W G} {M : Rig F L Φ}
    (h : r.Ready M) : (r.group J).Ready M where
  ready p := by
    let b := fun _ : J => r.blank
    let f := fun z j => r.V (p j) z
    suffices ∀ l : List J, l ≠ [] → ∃ c, M.Ready c (l.ten b) (fun z => l.ten (f z)) from
      this Finset.univ.toList (by simp; exact Finset.univ_nonempty.ne_empty)
    intro l
    induction l with
    | nil => exact fun he => (he rfl).elim
    | cons j l ih =>
      intro _
      simp only [List.ten_cons]
      by_cases he : l = []
      · simp only [he, List.ten_nil, mul_one]
        exact h.ready (p j)
      · obtain ⟨_, hj⟩ := h.ready (p j)
        obtain ⟨_, hl⟩ := ih he
        exact ⟨_, hj.mul hl⟩

variable [D.Here] {X : D.G.Ob}

namespace Valid
variable (h : r.Valid X)
include h
variable (A : ((X.word J).word I).Col) (m : I → WaveMode G ι (J → P))

theorem ampObj_group :
    (r.group J).ampObj A m = r.ampObj (A.flatten (.refl _)) (flattenModes m) := by
  rw [h.ampObj_flatten, ampObj, wordObj]
  simp only [obj_group]
  rfl

theorem horizontal_group :
    (r.group J).horizontal A m = r.horizontal (A.flatten (.refl _)) (flattenModes m) :=
  congrArg _ (h.ampObj_group A m)

end Valid

variable [FreeUl U] [Pack.Theory.{u}]

namespace Valid
variable (h : r.Valid X)
include h

variable (J) in
theorem group : (r.group J).Valid (X.word J) where
  blank := h.wordPack_blank J
  form m := by rw [obj_group]; exact h.form_word _

variable (A : ((X.word J).word I).Col)

theorem ampPack_group (m : I → WaveMode G ι (J → P)) :
    ((r.group J).ampPack A m).Same (r.ampPack (A.flatten (.refl _)) (flattenModes m)) := by
  rw [ampPack, wordPack]
  simp only [pack_group]
  exact (h.ampPack_flatten (flattenModes m) (.refl _) A).symm

theorem out_group :
    (r.group J).Out A = r.Out (A.flatten (.refl _)) := by
  funext
  exact propext (h.ampPack_group A (fun _ => .blank)).wit_iff

end Valid

variable (J) [DecidableEq J] [Nonempty J]
  {w : Words X P} {v : Vis X}

theorem Prefixes.group (h : r.Prefixes w v) (hr : r.Valid X) :
    (r.group J).Prefixes (w.group J) (v.group J) where
  prefixDistance p A := by
    rw [hr.horizontal_group, hr.horizontal_group, hr.out_group]
    exact h.prefixDistance (uncurry p) (A.flatten (.refl _))

variable [Zero P] {t : P → Z G → P}

theorem Agrees.group (h : r.Agrees w t) (hr : r.Valid X) :
    (r.group J).Agrees (w.group J) (groupTranslate t) where
  reg A m := by
    unfold Chart.Reg
    rw [hr.horizontal_group, Words.group_D, ← probes_flatten]
    exact h.reg _ _
  eq A m := by
    unfold Chart.Reg Chart.deg
    rw [hr.horizontal_group, Words.group_D, ← probes_flatten]
    exact h.eq _ _
  wit A m _ hm := by
    unfold Chart.Reg
    rw [Words.group_D, ← probes_flatten, (hr.ampPack_group A m).wit_iff]
    exact h.wit _ _ (isH_flatten hm)

variable {β : ℝ} {c : Corr P}

omit [Pack.Theory.{u}] [FreeUl U] in
theorem Compared.group (h : r.Compared w t β c v) (hr : r.Valid X) :
    (r.group J).Compared (w.group J) (groupTranslate t) β (c.group J) (v.group J) where
  cmp A m := by
    unfold horizontalLat
    rw [hr.horizontal_group]
    let B := A.flatten (.refl _)
    let p := uncurry (WaveCfg.probes U (groupTranslate t) m)
    change ((w.chart p).lat B).Compare (r.horizontalLat B (flattenModes m)) (v.lat B) β (c.on p B)
    unfold p
    rw [← probes_flatten]
    exact h.cmp _ _

theorem Sim.group (h : r.Sim w t β c v) :
    (r.group J).Sim (w.group J) (groupTranslate t) β (c.group J) (v.group J) where
  valid := h.valid.group J
  vis := h.vis.group J
  agrees := h.agrees.group J h.valid
  prefixes := h.prefixes.group J h.valid
  compared := h.compared.group J h.valid

end OAI.NumberTheory.BSD.RADCOM.Realize
