module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Duplex

/-!
# The marked sampling experiment
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Function Studio Scale Studio.Fabric Studio.Fabric.Op

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K]
variable {I : Batch} {E : Point}

variable {p : Panel K} {X : Hull E I K} {x y : ℕ} {k a : HP I K}
variable {D ι : Type} [Fintype D] [Fintype ι] [DecidableEq D] [DecidableEq ι]
variable {q : ℕ} [Fact q.Prime]
variable {l : LieQuotient K} {r : Rotor K q (D × ι)}
variable {dial : Dial X.F} {G : HS I K}

local notation "S" => ({mark x a} : Set (HD I K))
local notation "T" => seam x y G

/-- Certified sample readability, and extendibility along doubled seam. -/
structure Plays (p : Panel K) (dial : Dial X.F) (l : LieQuotient K)
    (r : Rotor K q (D × ι)) (x y : ℕ) (k : HP I K) (G : HS I K)
    (g : Matrix (D × ι) (D × ι) (X.F.Op X.F {seam x y G} (mark x k))) : Prop where
  use : p.Use X.F
  sound : dial.Sound p
  clean : r.Sound
  lesser : r.Lesser l
  awake : r.Awake
  ne : x ≠ y
  pin : k.IsPin
  sample : Sample p.P G
  big (s) (j i) : Dial.Big s (g j i)
  close {v : K} {a b : HP I K} {d : HD I K} :
    North r a → South r v b → Pocket p d →
    (p.bed I).w d x = HP.width a → (p.bed I).w d y = HP.width b →
    dial.Close g (r.U v) {mark y b, mark x a} d

namespace Plays

variable {g : Matrix (D × ι) (D × ι) (X.F.Op X.F {seam x y G} (mark x k))}
    (h : Plays (X := X) p dial l r x y k G g) (north : North r a)
variable {d : HD I K} {m : HB I} {v : K} {b : HP I K}

include h north

theorem mono : X.F.Monic S T :=
  h.use.monic (.seam_mark h.ne h.sample.nonneg north.nonneg h.sample.short)

theorem paid : X.F.Waive S (mark x k) :=
  (h.use.loom.covered x (north.apart h.pin)).symm.waive

private theorem guard (hb : South r v b) :
    X.F.Guard {mark y b, mark x a} T := by
  rw [Set.pair_comm]
  exact h.use.grip h.ne h.sample.nonneg h.sample.short north.nonneg hb.nonneg
    (north.grip hb h.sample.filled)

private theorem cover (hb : South r v b) :
    X.F.Covers (insert T S) {mark y b, mark x a} := by
  intro d
  rw [X.F.den_insert (h.mono north).nonneg]
  have le := (h.guard north hb).le (d-T)
  rw [sub_add_cancel] at le
  exact sup_le le (X.F.covers_subset (Set.subset_insert ..) d)

theorem detect (pd : Pocket p d)
    (active : (p.bed I).w d x = HP.width a)
    (low : Enough ((p.bed I).w d y)) :
    Injective (X.ping (mcut (Rotor.dCount g) (layer T S))
      (Set.subset_insert T S) (le_refl (d+mark x k)) 0) := by
  obtain ⟨n,v,m,left⟩ := h.awake.2
  let z : Zenith p d := ⟨pd.rect,pd.high⟩
  refine h.sound.detects (X := X) pd (z.cast h.use north.nonneg active) (Rotor.dCount g)
    (fun i => Rotor.dCount (r.U (v i))) m left ?_
  intro i
  obtain ⟨b,e,south⟩ := exists_South h.clean h.lesser (pd.high _) low (v i)
  exact ⟨_, h.cover north south, (h.paid north).cut (Set.subset_insert ..),
    z.twin h.use h.ne north.nonneg south.nonneg active e.symm,
    (h.close north south pd active e.symm).count (fun i (j : (D × ι) × D) => (j.2,i)) (fun _ j => j.1)⟩

theorem generate (c : Cradle p d x y a m) :
    Surjective (mpop (Rotor.gCount g) S d 1) := by
  let P : HP I K := HP.tag (fun _ _ => Classical.ofNonempty) m
  have pin : P.IsPin := HP.tag_isPin _ c.nn
  have ew : HP.width P = m := HP.width_tag ..
  have find (v : K) : ∃ b f, South r v b ∧ Duet d y m b P f := by
    obtain ⟨b,hb,south⟩ := exists_South h.clean h.lesser c.nn c.enough v
    exact ⟨b,_, south,rfl,hb,ew,south.apart pin⟩
  obtain ⟨_,_,_,j⟩ := find 1
  obtain ⟨n,v,matrix,right⟩ := h.awake.1
  refine h.sound.generate (c.bounce h.use j.swap) (c.pocket j)
    (Rotor.gCount g) (fun i => Rotor.gCount (r.U (v i))) matrix right ?_
    (fun j i => h.big _ j.1 (j.2,i)) ((h.paid north).cut (Set.subset_insert ..))
  intro i
  obtain ⟨b,f,south,w⟩ := find (v i)
  obtain ⟨h₁,h₂⟩ := c.blink_opposite h.use h.sound.toValid j.swap w
  have read := h.close north south (c.pocket w) (c.xw w) ((c.yw w).trans w.left.symm)
  exact ⟨_,_,_,c.bounce h.use w, c.pocket w,
    ⟨c.pierce h.use w.nn,(h.mono north).pierce,h.guard north south⟩,
    read.count (fun (j : (D × ι) × D) _ => j.1) (fun j i => (j.2,i)),
    h.cover north south, h₁,h₂⟩

end Plays
end OAI.NumberTheory.Langlands.BlochKato.TP.CX
