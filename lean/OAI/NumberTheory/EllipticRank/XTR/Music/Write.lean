module
public import OAI.NumberTheory.EllipticRank.XTR.Music.Grid

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Desk.Music
open OAI.NumberTheory.RankCircuits XTR HX HX.Obj
open NSA Growth ScaleSeq
set_option synthInstance.maxSize 4096

variable {p : Concert}
variable {G : Scale} [Big G] {k : HX.Sig G} {C : HX G k} {V : C.Obj}

abbrev Pitch := (grid receipt).index
abbrev weight := (grid receipt).weight

scoped instance : G.Small Pitch :=
  inferInstanceAs (G.Small (grid G).index)

@[internal] def off : Bit := ★(false)
@[internal] def onBit : Bit := ★(true)
theorem off_ne : onBit ≠ off := by standardize; decide

abbrev Slot := Pitch ×ᵢ Bit

open Classical in
/-- Threshold: slots with bit `off` address the score grid;
the other slots address above-grid. -/
@[internal] def level (s : Slot) :=
  if isnd s = off then weight (ifst s) else certRadius + 1

/-- Table index. -/
abbrev Note (p : Concert) := (Pad p ×ᵢ Track p) ×ᵢ Slot

scoped instance : Testable Pitch := Scale.Small.testable receipt Pitch

def set (t : ℝˢ) : Slot :=
  if h : t ≤ (grid receipt).hi then
    ipair (isub _ (HFinset.mem_pred.mpr (Grain.ceil_mem h))) off
  else ipair Classical.ofNonempty onBit

@[legal] theorem legal_set : Legal set := by unfold set; legal

theorem level_set {X : V.Flag} (g : X.On (grid G)) (t) :
    X.cut (level (set t)) = X.cut t := by
  unfold set
  split
  next h =>
    simp only [level,isnd_ipair,↓reduceIte,ifst_ipair,weight,Grain.weight,ival_isub]
    exact g.ceil h
  next h =>
    simp only [level,isnd_ipair,off_ne,↓reduceIte]
    rw [g.high (by rw [mesh.hi]; exact lt_add_one _),g.high (not_le.mp h)]

/- Cuts of decoded flags: bit-zero Slots open at their pitch. -/
open Classical in
def ink (u : Note p → V.Sub) (v : Pad p) (l : Track p) (t : ℝˢ) : V.Sub :=
  if play v = tempZero p.I then (0 : V.Flag).cut t
  else if t ≤ -certRadius then ⊤
  else ⋁ₕ i : Pitch, (if t ≤ weight i then u (ipair (ipair v l) (ipair i off)) else ⊥)

@[legal] theorem legal_ink : Legal (@ink p G _ k C) := by unfold ink; legal

variable {u : Note p → V.Sub}

theorem grained_ink (lu : Legal u) (v l) :
    Grained (ink u v l) (grid G) := by
  have bm : -certRadius ∈ grid G := (mesh (G:=G)).lo ▸ (grid G).lo_mem
  unfold ink
  by_cases z : play v = tempZero p.I
  · simp only [z,ite_true]; exact Flag.on_zero grid_zero
  simp only [ite_eq_right z]
  constructor
  · intro t s k
    split
    next h => rw [ite_eq_left (k _ bm h)]
    split
    · exact le_top
    refine Sub.join_mono ?_
    intro i
    split
    next h => rw [ite_eq_left (k (weight i) (Grain.weight_mem (s:=grid G) i) h)]
    exact bot_le
  · intro t k; exact ite_eq_left (k _ bm)
  · intro t k
    rw [ite_eq_right (not_le.mpr (k _ bm)),eq_bot_iff]
    refine Sub.join_le ?_
    intro i
    rw [ite_eq_right (not_le.mpr (k (weight i) (Grain.weight_mem (s:=grid G) i)))]

open Classical in
/-- Decode a legal table as flags. Join at-or-above-threshold entries
of the table, except where we prescribe the cut (see `ink`). -/
def decode (w : Note p → V.Sub) (v : Pad p) (l : Track p) : V.Flag :=
  if h : Legal w then Flag.make _ _ (grained_ink h v l)
  else 0

@[legal] theorem legal_decode : Legal (@decode p G _ k C) := by
  legal_intro J W lw x lx v lv t lt
  simp only [decode,dite_eq_left (lx.legal _)]
  legal

theorem decode_grid (lu : Legal u) (v l) : (decode u v l).On (grid G) := by
  rw [decode,dite_eq_left lu]; exact Flag.make_on ..

theorem decode_cut (lu : Legal u) (v l t) :
    (decode u v l).cut t = ink u v l t := by rw [decode,dite_eq_left lu]; rfl

theorem decode_zero (lu : Legal u) {v} (z : play v = tempZero p.I) (l) :
    decode u v l = 0 := by
  ext1 t; rw [decode_cut lu,ink,ite_eq_left z]

/-- Flags indexed by grid temperature and lane. -/
abbrev Sheet (p : Concert) (V : C.Obj) := Pad p → Track p → V.Flag

/-- Tabulate cuts. -/
def encode (X : Sheet p V) (j : Note p) : V.Sub :=
  (X (ifst (ifst j)) (isnd (ifst j))).cut (level (isnd j))

omit [Big G] in
@[legal] theorem legal_encode : Legal (@encode p G k C) := by unfold encode; legal

/-- Tabulate after decoding. -/
def emit (w : Note p → V.Sub) := encode (decode w)
@[legal] theorem legal_emit : Legal (@emit p G _ k C) := by unfold emit; legal

theorem id_decode {X : Sheet p V}
    (on_grid : ∀ v l, (X v l).On (grid G))
    (zero : ∀ v l, play v = tempZero p.I → X v l = 0) (lx : Legal X) :
    decode (encode X) = X := by
  funext v l
  by_cases z : play v = tempZero p.I
  · rw [decode_zero (by legal) z,zero v l z]
  have lu : Legal (encode X) := by legal
  suffices h : ∀ a ∈ grid G, (decode (encode X) v l).cut a = (X v l).cut a from
    le_antisymm ((decode_grid lu v l).le_of (fun a ha => (h a ha).le))
      ((on_grid v l).le_of (fun a ha => (h a ha).ge))
  intro a ha
  rw [decode_cut lu,ink,ite_eq_right z]
  split
  next h => rw [(on_grid v l).low (by rw [mesh.lo]; exact h)]
  simp only [encode,ifst_ipair,isnd_ipair,level,↓reduceIte]
  apply le_antisymm
  · refine Sub.join_le ?_
    intro i; split
    next h => exact (X v l).antitone h
    exact bot_le
  · obtain ⟨i,e⟩ := Grain.exists_weight_eq ha
    refine le_trans ?_ (Sub.le_join _ (i : Pitch))
    rw [show weight i = a from e,ite_eq_left le_rfl]

def choose (v : Pad p) (l : Track p) (a : ℝˢ) : Note p :=
  ipair (ipair v l) (set a)

@[legal] theorem legal_choose : Legal (@choose p) := by unfold choose; legal

/-- Every cut addressed. -/
theorem key_emit (lu : Legal u) (v l a) :
    emit u (choose v l a) = (decode u v l).cut a := by
  simp only [emit,encode,choose,ifst_ipair,isnd_ipair]
  exact level_set (decode_grid lu v l) _
