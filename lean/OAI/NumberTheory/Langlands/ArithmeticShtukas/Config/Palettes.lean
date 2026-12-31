module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Maple
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Resolve
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stage

/-!
# Geometry recipes for CM probes

These are for low/high configurations and their lag applications. Two slot nests:

* `nest`: arbitrary ready choice of packet legs and an absolute
  visit, using actual displacement. For a wall visit we can and do
  require packet legs off the wall.
* `slotNest`: high packet legs and turns that restore the letters;
  the turns may vary (and are not part of the nest). Use displacement
  −μ, chosen so that rotating the high block to the front pins back at zero.

Both have Halo at the artificial-separation limiting tags (packet legs
residual). No dependence on lag or disks in the nest itself.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

open LatticeModifications Tori FieldSetup Scope

variable {F : Type} [Field F] [NumberField F] (g : Config F)
    {p : Nat.Primes} (l : g.setup.Scope p) (J : g.d.Leg → Bool) (f r : Fold g.d.Leg)

def nest : l.Nest := ⟨g.shape l f r,J,disp (g.d.eta J) l.perm f.turn⟩

def slotNest : l.Nest := ⟨g.slot l,g.d.hi,-g.d.mu⟩

variable (p) in
abbrev mist := g.tones p (f.limiting J)

lemma nest_ready (h : g.d.GoodHist J) : (g.nest l J f r).Ready := by
  apply Nest.ready
  have e := (GoodD.zero l.perm _ h.sum_eta).fold f.turn
  rw [zero_add, Lists.fold_eta (w:=panel) J l.perm f] at e
  exact e

lemma slotNest_ready : (g.slotNest l).Ready := by
  apply Nest.ready
  have e := (g.d.goodHist_hi.blocks (θ:=l.perm) panel).sum_eta
  change ∑ i, (g.slotNest l).c i = 0 at e
  rw [GoodD,e,add_zero]
  change Tori.shift l.perm (-g.d.mu) = _
  rw [map_neg, Lists.shift_mu]
  rfl

lemma nest_halo_of_aligns (h : g.d.Aligns J l.perm f) :
    (g.nest l J f r).Halo (g.mist p J f) := by
  obtain ⟨w,e,hw⟩ := h.aligned
  exact ⟨_,_,_,_,.trans (r:=g.chime l J f) (t:=false) (.same ⟨rfl,rfl,rfl⟩) (g.reaches _ _ e),
    g.aligned_arranged _ _ _ hw h.good,g.aligned_lit _ _ _ hw⟩

lemma nest_halo (h : g.d.Ready J) (hf : g.d.Alcove f) :
    (g.nest l J f r).Halo (g.mist p J f) :=
  g.nest_halo_of_aligns _ _ _ _ (h.aligns hf.lowOk hf.reach)

lemma slotNest_halo : (g.slotNest l).Halo (g.lids p) := by
  have k i : g.d.turned l.perm (g.d.highFold 0).turn i = g.d.letter i :=
    Lists.turned_of_zero (by simp)
  obtain ⟨w,e,a,_⟩ := Lists.high_aligned _ k
  have eq : g.lids p = g.mist p g.d.hi (g.d.highFold 0) :=
    congrArg (g.tones p) (funext (fun i => by cases i <;> rfl))
  rw [eq]
  exact g.nest_halo_of_aligns l _ _ (g.d.highFold 0) ⟨g.d.goodHist_hi,w,e,a⟩

/-- Solo chamber or a wall witnessed off the active set. -/
def Shield : Prop :=
  f = r ∨
    f.turn = r.turn ∧ ∃ l i j w, f.order = l ++ i :: j :: w ∧
      r.order = l ++ j :: i :: w ∧ f.turn i ≠ f.turn j ∧ J i = false ∧ J j = false

lemma exists_shield (hf : g.d.Alcove f) (h : f = r ∨ f.Wall r) :
    ∃ J, g.d.Ready J ∧ g.Shield J f r := by
  rcases h with e|⟨ht,w,i,j,v,e,e',hne⟩
  · exact ⟨_,g.d.ready_cold,.inl e⟩
  obtain ⟨J,hJ,hi,hj⟩ := hf.lowOk.ready_off g.hn hne
  exact ⟨J,hJ,.inr ⟨ht,w,i,j,v,e,e',hne,hi,hj⟩⟩

lemma nest_legal (h : g.Shield J f r) :
    ((g.nest l J f r).cue (g.mist p J f)).Legal := by
  rcases h with rfl|⟨_,w,i,j,v,e,e',hne,hi,hj⟩
  · exact g.shape_legal ..
  have h' : f.limiting J i ≠ f.limiting J j := by simp [Fold.limiting,hi,hj,hne]
  exact ⟨g.shape_neutral l f r,.inr ⟨i,j,⟨_,_,e,e'⟩,hue_distinct_of _ _ rfl rfl h'⟩⟩

lemma has_active (h : g.d.GoodHist J) : ∃ i, J i = true := by
  by_contra! ha
  have e : g.d.order.filter J = [] := List.filter_eq_nil_iff.mpr fun i _ => ha i
  have := h.length_eq
  rw [e, List.length_map,g.d.length_high] at this
  exact g.N_pos.ne this

section Stage

variable (s : Stage g.d.N)

/-- High packets for generic stocks. -/
def stageMaple : g.setup.Maple s.Packet :=
  ⟨fun i => (g.d.letter i).toStep _, Sum.elim (fun _ => none) (fun j => some (s.pack j))⟩

lemma stageMaple_active : (g.stageMaple s).active = g.d.hi := by
  funext i; cases i <;> rfl

lemma stageMaple_eta : (g.stageMaple s).η = g.d.eta g.d.hi := by
  funext i; cases i <;> rfl

lemma stageMaple_ok : (g.stageMaple s).OK where
  rank _ := rfl
  used j := by
    refine ⟨.inr (s.head j), ?_⟩
    simp [stageMaple]
  zero := by rw [stageMaple_eta]; exact g.d.goodHist_hi.sum_eta

/-- Usually the turns here are static small integers. -/
def stageRig {I : Type*} (x : I → s.Packet → Idele g.E)
    (k : I → g.d.High → ℤ) : l.Rigging s.Packet I :=
  ⟨g.slotNest l,x,fun i => (g.d.highFold (k i)).turn⟩

lemma stageRig_reads {I : Type*} (x k) (i : I)
    (hk : ∀ a, g.d.turned l.perm (g.d.highFold (k i)).turn a = g.d.letter a) :
    (g.stageRig l s x k).Reads (g.stageMaple s) i where
  active := (g.stageMaple_active s).symm
  step j := by
    change (g.slot l).step j = _
    rw [slot_step,← hk]
    rfl

end Stage

section Artificial

variable (A : Type) [Unique A]

/-- Artificial single packet. Type arbitrary singleton, for compatibility
with horizontal geometric usages. -/
def maple : g.setup.Maple A :=
  ⟨fun i => (g.d.letter i).toStep _, fun i => if J i then some default else none⟩

lemma maple_active : (g.maple J A).active = J := by
  funext i
  simp only [Maple.active,maple]
  cases J i <;> rfl

lemma maple_eta : (g.maple J A).η = g.d.eta J := by
  funext i
  rw [Maple.η,maple_active]
  rfl

lemma maple_ok (h : g.d.GoodHist J) : (g.maple J A).OK where
  rank _ := rfl
  used j := by
    obtain ⟨i,hi⟩ := g.has_active J h
    exact ⟨i,by simp [maple,hi]; exact Subsingleton.elim ..⟩
  zero := by rw [maple_eta]; exact h.sum_eta

/-- Artificial rigging in the absolute configuration. -/
def rig {I : Type*} : l.Rigging A I :=
  ⟨g.nest l J f r,1,fun _ => f.turn⟩

lemma rig_reads {I : Type*} (i : I) :
    (g.rig l J f r A).Reads (g.maple J A) i where
  active := (g.maple_active J A).symm
  step _ := rfl

/-- Artificial rigging for high turns (variable in the long configuration). -/
def drive {I : Type*} (k : I → g.d.High → ℤ) : l.Rigging A I :=
  ⟨g.slotNest l,1,fun i => (g.d.highFold (k i)).turn⟩

lemma drive_reads {I : Type*} (k) (i : I)
    (hk : ∀ a, g.d.turned l.perm (g.d.highFold (k i)).turn a = g.d.letter a) :
    (g.drive l A k).Reads (g.maple g.d.hi A) i where
  active := (g.maple_active _ A).symm
  step j := by
    change (g.slot l).step j = _
    rw [slot_step,← hk]
    rfl

end Artificial
