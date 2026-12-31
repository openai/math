module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysCount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysDigits
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Bookkeeping with clear words

Direct algebraic consequences of the setup of a catalog.
* Raw charges and codes.
* Basic operations on clear words.
* The tone cue. The code witness need not be unique (the catalog
  requirements address uniqueness up to a finite horizon). The cue
  is independent of the witness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Book

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ZoomCalc.Tablet

theorem limit_mono : Monotone limit :=
  fun _ _ h => Nat.pow_le_pow_left (Nat.mul_le_mul_left 100 h) 10

theorem limit_add (i j : ℕ) : limit i + limit j ≤ limit (i+j) := by
  simp only [limit, mul_add]
  generalize 100*i = a
  generalize 100*j = b
  rw [show 10 = 9+1 from rfl, pow_succ a 9, pow_succ b 9, pow_succ (a+b) 9, mul_add]
  exact Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_right ..) _))
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_left ..) _))

variable [Zoom] (b : Book)

-- Basic accounting

theorem read_zero : b.read 0 = 0 := Word.zero_dot _

theorem read_neg (z : b.Code) : b.read (-z) = -b.read z := Word.neg_dot ..

theorem read_add (z t : b.Code) : b.read (z+t) = b.read z + b.read t :=
  Word.add_dot ..

theorem read_sub (z t : b.Code) : b.read (z-t) = b.read z - b.read t :=
  Word.sub_dot ..

theorem charge_zero : b.charge 0 = 0 := Word.zero_dot _

theorem charge_neg (z : Word b.Wave) : b.charge (-z) = -b.charge z := Word.neg_dot ..

theorem charge_add (z t : Word b.Wave) : b.charge (z+t) = b.charge z + b.charge t :=
  Word.add_dot ..

theorem charge_sub (z t : Word b.Wave) : b.charge (z-t) = b.charge z - b.charge t :=
  Word.sub_dot ..

theorem charge_singleton (i : b.Letter) :
    b.charge (Ink.word {i}) = b.letterFreq i := by
  rw [charge, Ink.word_singleton, Word.single_dot, letterFreq]

theorem read_one_lock (h : b.Lock) :
    b.read (.one (.inl h)) = b.lock h := Word.one_dot _ _

theorem read_one_probe (p : b.Probe) :
    b.read (.one (.inr p)) = b.probe p := Word.one_dot _ _

variable {b} {m n : Ink b.Wave} {z t : b.Code}

namespace ClearVia

theorem clear (h : b.ClearVia m z) : b.Clear m := ⟨_, h⟩

theorem add (h : b.ClearVia m z) (g : b.ClearVia n t) :
    b.ClearVia (m+n) (z+t) := by
  constructor
  · rw [Ink.word_add, h.1, g.1, read_add]
  · rw [Multiset.card_add]
    exact (Word.len_add_le ..).trans ((Nat.add_le_add h.2 g.2).trans (limit_add ..))

theorem flip (h : b.ClearVia m z) : b.ClearVia m.flip (-z) := by
  constructor
  · rw [Ink.word_flip, h.1, read_neg]
  · rw [Word.len_neg, Ink.card_flip]; exact h.2

theorem of_zero (h : m.word = 0) : b.ClearVia m 0 :=
  ⟨h.trans b.read_zero.symm, by simp⟩

end ClearVia

namespace Clear

theorem of_zero (h : m.word = 0) : b.Clear m := (ClearVia.of_zero h).clear

theorem zero : b.Clear 0 := .of_zero rfl

theorem add (h : b.Clear m) (g : b.Clear n) : b.Clear (m+n) :=
  (h.choose_spec.add g.choose_spec).clear

theorem flip (h : b.Clear m) : b.Clear m.flip :=
  h.choose_spec.flip.clear

private theorem of_one (i : b.Lock ⊕ b.Probe) : b.Clear (b.read (Word.one i)).ink := by
  by_cases h : b.read (Word.one i) = 0
  · rw [h, Word.ink_zero]; exact .zero
  refine ⟨Word.one i, Word.word_ink _, ?_⟩
  rw [Word.len_one]
  exact (limit_mono (show 1 ≤ (b.read (Word.one i)).len from
    Nat.pos_of_ne_zero (Word.len_eq_zero.not.mpr h))).trans' (by decide)

theorem lock (i : b.Lock) : b.Clear (b.lock i).ink := by
  rw [← read_one_lock]; exact of_one _

theorem probe (p : b.Probe) : b.Clear (b.probe p).ink := by
  rw [← read_one_probe]; exact of_one _

theorem dot_zero {M : Type*} [AddCommGroup M] {f : b.Wave → M}
    (h : b.Clear m)
    (hl : ∀ i, (b.lock i).dot f = 0) (hp : ∀ p, (b.probe p).dot f = 0) :
    m.word.dot f = 0 := by
  rcases h with ⟨t,e,_⟩
  rw [e, read, Word.dot_dot]
  refine (Word.dot_congr t ?_).trans t.dot_zero
  rintro (i | p) _
  · exact hl i
  · exact hp p

end Clear

@[simp] theorem clear_flip : b.Clear m.flip ↔ b.Clear m :=
  ⟨fun h => m.flip_flip ▸ h.flip, fun h => h.flip⟩

theorem narrator_of_not (h : ¬b.Clear m) : b.narrator m = 0 := dite_eq_right h

def callBeat (b : Book) (z : b.Code) : Beat :=
  z.dot (Sum.elim (fun _ => 0) b.tone)

theorem cue_of_not (h : ¬b.Clear m) : b.cue m = 0 := by
  rw [cue, narrator_of_not h, Word.zero_dot]

variable [Request] [Design] [Forecast] {s : Stage}

/-! ## Local parts -/

namespace Local

theorem mono (h : b.Local s n) (e : m ≤ n) : b.Local s m :=
  fun _ hi _ hj => h _ (Multiset.mem_of_le e hi) _ (Multiset.mem_of_le e hj)

theorem zero : b.Local s 0 :=
  fun _ hi => (Multiset.notMem_zero _ hi).elim

theorem singleton (a : b.Letter) : b.Local s {a} := by
  intro i hi j hj
  rw [Multiset.mem_singleton] at hi hj
  rw [hi, hj, sub_self]
  exact .zero

theorem flip (h : b.Local s m) : b.Local s m.flip :=
  fun _ hi j hj => h _ (Ink.mem_flip.mp hi) (-j.1,j.2) (Ink.mem_flip.mp hj)

theorem add (h : b.Local s m) (g : b.Local s n)
    (h' : ∀ i ∈ m, ∀ j ∈ n, Price 0 (b.pitch s i.2 - b.pitch s j.2)) :
    b.Local s (m+n) := by
  intro i hi j hj
  rcases Multiset.mem_add.mp hi with hi|hi <;>
    rcases Multiset.mem_add.mp hj with hj|hj
  · exact h i hi j hj
  · exact h' i hi j hj
  · exact (h' j hj i hi).sub_symm
  · exact g i hi j hj

theorem of_close (y : K) (h : ∀ i ∈ m, Price 0 (b.pitch s i.2 - y)) :
    b.Local s m :=
  fun _ hi _ hj => (h _ hi).sub_trans (h _ hj).sub_symm

theorem sector (h : b.Local s m) : b.Sector s m :=
  ⟨m, 0, (add_zero _).symm, h, .zero⟩

end Local

theorem Clear.sector (h : b.Clear m) : b.Sector s m :=
  ⟨0, m, (zero_add _).symm, .zero, h⟩

namespace Sector

theorem zero : b.Sector s 0 := Local.zero.sector
theorem singleton (a : b.Letter) : b.Sector s {a} := (Local.singleton _).sector

theorem flip (h : b.Sector s m) : b.Sector s m.flip := by
  rcases h with ⟨n, r, rfl, hn, hr⟩
  exact ⟨_,_,Ink.flip_add ..,hn.flip,hr.flip⟩

theorem add_clear (h : b.Sector s m) (g : b.Clear n) : b.Sector s (m+n) := by
  rcases h with ⟨k, r, rfl, hk, hr⟩
  exact ⟨k, r+n, add_assoc .., hk, hr.add g⟩

end Sector

@[simp] theorem local_flip : b.Local s m.flip ↔ b.Local s m :=
  ⟨fun h => m.flip_flip ▸ h.flip, fun h => h.flip⟩

@[simp] theorem sector_flip : b.Sector s m.flip ↔ b.Sector s m :=
  ⟨fun h => m.flip_flip ▸ h.flip, fun h => h.flip⟩

/-! ## Tones -/

namespace Structural

theorem allows_callBeat (h : b.Structural s) (z : b.Code) :
    s.Allows (1.6 * s.fy s.b') (b.callBeat z) := by
  let G : AddSubgroup Beat := {
    carrier := {i | s.Allows (1.6 * s.fy s.b') i}
    add_mem' := fun ha hb => Stage.Allows.add ha hb
    neg_mem' := fun ha => Stage.Allows.neg ha
    zero_mem' := s.allows_zero }
  rw [callBeat, Word.dot_def]
  apply G.sum_mem
  intro j _
  apply G.zsmul_mem
  cases j with
  | inl _ => exact G.zero_mem
  | inr p => exact (h.need p).broad

theorem allows_cue (h : b.Structural s) (m : Ink b.Wave) :
    s.Allows (1.6 * s.fy s.b') (b.cue m) := h.allows_callBeat _

end Structural

namespace Balance

theorem charge_read (h : b.Balance s) (z : b.Code) :
    b.charge (b.read z) = (s.sound (b.callBeat z), 0) := by
  let F : Beat →+ Freq := {
    toFun i := (s.sound i, 0)
    map_zero' := Prod.ext s.sound_zero rfl
    map_add' i j := Prod.ext (s.sound_add i j) (add_zero _).symm }
  show _ = F _
  rw [charge, read, Word.dot_dot, callBeat, Word.map_dot]
  refine Word.dot_congr z ?_
  rintro (u|p) _
  · exact (h.charge_lock u).trans (map_zero F).symm
  · exact h.charge_probe p

theorem charge_of_clear (h : b.Balance s) (hm : b.Clear m) :
    b.charge m.word = (s.sound (b.cue m), 0) := by
  rw [(b.clearVia_narrator hm).1, h.charge_read]
  rfl

theorem clear_of_sector (h : b.Balance s) (hm : b.Sector s m)
    (hc : m.card ≤ s.storeCap) (hz : (b.charge m.word).2 = 0) : b.Clear m := by
  rcases hm with ⟨n, r, rfl, hl, hr⟩
  rw [Ink.word_add, charge_add, h.charge_of_clear hr, Prod.snd_add, add_zero] at hz
  rw [Multiset.card_add] at hc
  exact (h.clear ((Nat.le_add_right ..).trans hc) hl hz).add hr

end Balance

namespace Valid

variable (hb : b.Valid s) (hs : s.Valid)
include hb hs

theorem cue_eq_callBeat (hm : b.Clear m) (hw : m.word = b.read z) :
    b.cue m = b.callBeat z := by
  have hwid : 1.6 * s.fy s.b' ≤ s.fy (100 * s.b') := by eprice [s.weight_pos]
  refine hs.eq_of_sound ((hb.allows_cue m).mono hwid) ((hb.allows_callBeat z).mono hwid) ?_
  have h := hb.charge_of_clear hm
  rw [hw, hb.charge_read] at h
  exact congrArg Prod.fst h.symm

theorem cue_of_word_zero (hz : m.word = 0) : b.cue m = 0 := by
  rw [hb.cue_eq_callBeat hs (.of_zero hz) (hz.trans b.read_zero.symm), callBeat, Word.zero_dot]

theorem cue_lock (i : b.Lock) : b.cue (b.lock i).ink = 0 := by
  rw [hb.cue_eq_callBeat hs (.lock i) (by rw [Word.word_ink, b.read_one_lock i]),
    callBeat, Word.one_dot]; rfl

theorem cue_probe (p : b.Probe) : b.cue (b.probe p).ink = b.tone p := by
  rw [hb.cue_eq_callBeat hs (.probe p) (by rw [Word.word_ink, b.read_one_probe p]),
    callBeat, Word.one_dot]; rfl

theorem cue_add (hm : b.Clear m) (hn : b.Clear n) : b.cue (m+n) = b.cue m + b.cue n :=
  (hb.cue_eq_callBeat hs (hm.add hn)
    ((b.clearVia_narrator hm).add (b.clearVia_narrator hn)).1).trans (Word.add_dot ..)

theorem cue_flip (m : Ink b.Wave) : b.cue m.flip = -b.cue m := by
  by_cases hm : b.Clear m
  · exact (hb.cue_eq_callBeat hs hm.flip (b.clearVia_narrator hm).flip.1).trans (Word.neg_dot ..)
  rw [cue_of_not (clear_flip.not.mpr hm), cue_of_not hm, neg_zero]

end Valid

/-! ## Some liftability lemmas -/

theorem Geography.lifts_charge (h : b.Geography s) : Lifts b.charge :=
  LiftsOn.word_dot (f := fun _ => b.freq) .id (.post (.snd .id) h.lifts_freq)

namespace Structural

variable (h : b.Structural s)
include h

theorem lifts_team : Lifts b.team := h.lifts_weight.standard _
theorem lifts_side : Lifts b.side := h.lifts_weight.standard _

theorem lifts_read : Lifts b.read :=
  LiftsOn.word_dot (f := fun _ => Sum.elim b.lock b.probe) .id
    (.post (.snd .id) (lifts_sum_elim h.lifts_lock h.lifts_probe))

theorem lifts_callBeat : Lifts b.callBeat :=
  LiftsOn.word_dot (f := fun _ => Sum.elim (fun _ => 0) b.tone) .id
    (.post (.snd .id) (lifts_sum_elim (.const _) h.lifts_tone))

theorem lifts_clearVia {A R : Type} [Reps A R] {M : A → Ink b.Wave} {Z : A → b.Code}
    {U : Set A} (hm : LiftsOn M U) (hz : LiftsOn Z U) :
    LiftsOn (fun a => b.ClearVia (M a) (Z a)) U :=
  .and (hm.ink_word.eq (hz.post h.lifts_read))
    ((hz.word_len.pair hm.ms_card).standard (fun p => p.1 ≤ limit p.2))

theorem exists_narration :
    ∃ f : Ink b.Wave → b.Code, Lifts f ∧
      (∀ m, b.Clear m → b.ClearVia m (f m)) ∧ (∀ m, ¬b.Clear m → f m = 0) := by
  have aux (N : ℕ) :
      ∃ f : Ink b.Wave → b.Code, Lifts f ∧
        ∀ m, m.card = N → b.Clear m → b.ClearVia m (f m) := by
    let C := {z : b.Code // Word.len z ≤ limit N}
    let : Nonempty C := ⟨⟨0, by simp⟩⟩
    have hG : LiftsOn (fun p : Ink b.Wave × C => b.ClearVia p.1 p.2.val)
        (Set.univ ×ˢ Set.univ) :=
      h.lifts_clearVia (.fst .id) (.val (.snd .id))
    obtain ⟨f, hf, ok⟩ := hG.skolem_tab
    exact ⟨_, hf.val, fun m hm ⟨z,hz⟩ =>
      ok m trivial ⟨⟨z,by rw [← hm]; exact hz.2⟩,hz⟩⟩
  choose f hf ok using aux
  let g (m : Ink b.Wave) := f m.card m
  have hg : Lifts g := by
    refine LiftsOn.glue (fun N m => m.card = N)
      (fun N => (LiftsOn.id.ms_card.eq (.const N)).detect)
      (fun m _ => ⟨_,rfl⟩) ?_
    intro N
    exact ((hf N).mono (Set.subset_univ _)).congr fun m h => by dsimp [g]; rw [h.2]

  classical
  refine ⟨_, (h.lifts_clearVia .id hg).if_then_else hg (.const 0), ?_, ?_⟩
  · intro m hm
    have hv : b.ClearVia m (g m) := ok _ m rfl hm
    simpa only [ite_eq_left hv] using hv
  · intro m hm
    exact ite_eq_right (fun hv => hm ⟨_,hv⟩)

theorem lifts_clear : Lifts b.Clear :=
  let ⟨_, hf, ok, _⟩ := h.exists_narration
  (h.lifts_clearVia .id hf).congr fun m _ => propext ⟨ClearVia.clear, ok m⟩

end Structural

theorem Valid.lifts_cue (hb : b.Valid s) (hs : s.Valid) : Lifts b.cue := by
  obtain ⟨f, hf, ok, hz⟩ := hb.exists_narration
  refine (hf.post hb.lifts_callBeat).congr fun m _ => ?_
  by_cases hm : b.Clear m
  · exact (hb.cue_eq_callBeat hs hm (ok m hm).1).symm
  · dsimp only
    rw [hz m hm, callBeat, Word.zero_dot, cue_of_not hm]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Book
