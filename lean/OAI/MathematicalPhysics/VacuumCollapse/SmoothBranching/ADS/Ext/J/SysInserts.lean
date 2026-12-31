module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Book.SysWords

/-!
# Extensions and inclusions of catalogs

See ADS junction bootstrapping: building the catalog of primaries
for more teams, in stages. Elementary operations for `InBook`
and `InAlbum`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc
open scoped ZoomCalc.Tablet

variable [Zoom]

namespace InBook

def refl (a : Book) : InBook a a :=
  ⟨.refl _, .refl _, .refl _⟩

variable {a b c : Book}

def trans (e : InBook a b) (f : InBook b c) : InBook a c :=
  ⟨e.wave.trans f.wave, e.lock.trans f.lock, e.probe.trans f.probe⟩

variable {e : InBook a b} {f : InBook b c}

/-- The embedding covers each team it meets. -/
def Whole (e : InBook a b) : Prop := ∀ i : a.Wave, e.Full (a.team i)

theorem Full.refl (t : Team) : (refl a).Full t :=
  ⟨fun i _ => ⟨i,rfl⟩, fun h _ => ⟨h,rfl⟩, fun _ p => ⟨p,rfl⟩⟩

def letter (e : InBook a b) : a.Letter ↪ b.Letter :=
  Function.Embedding.prodMap (.refl _) e.wave

def key (e : InBook a b) : (a.Lock ⊕ a.Probe) ↪ (b.Lock ⊕ b.Probe) :=
  Function.Embedding.sumMap e.lock e.probe

namespace Respects

variable (h : e.Respects)
include h

theorem team (i) : b.team (e.wave i) = a.team i := congrArg Weight.team (h.weight i)

theorem side (i) : b.side (e.wave i) = a.side i := congrArg Weight.side (h.weight i)

omit h in
theorem refl : (refl a).Respects where
  freq _ := rfl
  voice _ := rfl
  weight _ := rfl
  bond _ := rfl
  lock _ := (Word.push_id _).symm
  lockTeam _ := rfl
  probe _ := (Word.push_id _).symm
  tone _ := rfl
  layer _ := rfl
  lifts_wave := .id
  lifts_lock := .id
  lifts_probe := .id

theorem trans (g : f.Respects) : (e.trans f).Respects where
  freq i := (g.freq _).trans (h.freq i)
  voice i := (g.voice _).trans (h.voice i)
  weight i := (g.weight _).trans (h.weight i)
  bond i := (g.bond _).trans (congrArg f.wave (h.bond i))
  lock i := (g.lock (e.lock i)).trans (by rw [h.lock]; exact (Word.push_comp ..).symm)
  lockTeam i := (g.lockTeam _).trans (h.lockTeam i)
  probe i := (g.probe (e.probe i)).trans (by rw [h.probe]; exact (Word.push_comp ..).symm)
  tone i := (g.tone _).trans (h.tone i)
  layer i := (g.layer _).trans (h.layer i)
  lifts_wave := h.lifts_wave.post g.lifts_wave
  lifts_lock := h.lifts_lock.post g.lifts_lock
  lifts_probe := h.lifts_probe.post g.lifts_probe

theorem charge (w) : b.charge (Word.push e.wave w) = a.charge w := by
  rw [Book.charge, Book.charge, Word.push_dot]
  exact Word.dot_congr _ (fun i _ => h.freq i)

theorem read (z) : b.read (Word.push e.key z) = (a.read z).push e.wave := by
  rw [Book.read, Book.read, ← Word.dot_one_map _ e.wave, Word.push_dot, Word.dot_dot]
  refine Word.dot_congr _ ?_

  rintro (i|i) _ <;> rw [Word.dot_one_map]
  · exact h.lock _
  · exact h.probe _

theorem clearVia {m z} (hv : a.ClearVia m z) : b.ClearVia (m.push e.wave) (z.push e.key) := by
  constructor
  · rw [Word.word_push, hv.1, h.read]
  · rw [Ink.card_push]
    exact (Word.len_push_le ..).trans hv.2

theorem clear {m} (hv : a.Clear m) : b.Clear (m.push e.wave) :=
  (h.clearVia hv.choose_spec).clear

theorem letterFreq (u) : b.letterFreq (e.letter u) = a.letterFreq u :=
  congrArg ((u.1 : ℤ) • ·) (h.freq u.2)

theorem letterVoice (u) : b.letterVoice (e.letter u) = a.letterVoice u :=
  congrArg (fun x : Voice => if u.1 = 1 then x else x.opp) (h.voice u.2)

variable [Request] [Design] [Forecast] (s : Stage)

theorem lab (i) : b.lab s (e.wave i) = a.lab s i := congrArg s.frame.lab (h.freq i)

theorem pitch (i) : b.pitch s (e.wave i) = a.pitch s i := congrArg Label.pitch (h.lab s i)

theorem note (i) : b.note s (e.wave i) = a.note s i :=
  congrArg₂ Label.note (h.lab s i) (h.voice i)

theorem reed (i) : b.reed s (e.wave i) = a.reed s i := congrArg s.frame.reed (h.note s i)

theorem letterNote (u) : b.letterNote s (e.letter u) = a.letterNote s u :=
  congrArg₂ Label.note (congrArg s.frame.lab (h.letterFreq u)) (h.letterVoice u)

end Respects

theorem Full.trans {t : Team} (h : e.Full t) (g : f.Full t) (gf : f.Respects) :
    (e.trans f).Full t where
  wave i hi := by
    obtain ⟨j,rfl⟩ := g.wave i hi
    obtain ⟨k,rfl⟩ := h.wave j ((gf.team j).symm.trans hi)
    exact ⟨k,rfl⟩
  lock i hi := by
    obtain ⟨j,rfl⟩ := g.lock i hi
    obtain ⟨k,rfl⟩ := h.lock j ((gf.lockTeam j).symm.trans hi)
    exact ⟨k,rfl⟩
  probe ht := (g.probe ht).comp (h.probe ht)

theorem Whole.trans (h : e.Whole) (g : f.Whole) (he : e.Respects) (gf : f.Respects) :
    (e.trans f).Whole :=
  fun i => (h i).trans (he.team i ▸ g _) gf

variable (a b)

def inl : InBook a (a.append b) := ⟨.inl, .inl, .inl⟩

theorem Respects.inl : (inl a b).Respects :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
   fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, .inl .id, .inl .id, .inl .id⟩

def inr : InBook b (a.append b) := ⟨.inr, .inr, .inr⟩

theorem Respects.inr : (inr a b).Respects :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
   fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, .inr .id, .inr .id, .inr .id⟩

end InBook

namespace InAlbum

variable (a b : Album)

def refl : InAlbum a a := ⟨.refl _⟩
def inl : InAlbum a (a.append b) := ⟨.inl ..⟩
def inr : InAlbum b (a.append b) := ⟨.inr ..⟩

theorem Respects.refl : (refl a).Respects := ⟨.refl, fun _ => rfl⟩
theorem Respects.inl : (inl a b).Respects := ⟨.inl .., fun _ => rfl⟩
theorem Respects.inr : (inr a b).Respects := ⟨.inr .., fun _ => rfl⟩

variable {a b} {c : Album} {e : InAlbum a b} {f : InAlbum b c}

def trans (e : InAlbum a b) (f : InAlbum b c) : InAlbum a c :=
  ⟨e.toInBook.trans f.toInBook⟩

theorem Respects.trans (h : e.Respects) (g : f.Respects) : (e.trans f).Respects :=
  ⟨h.toRespects.trans g.toRespects, fun i => (g.amp _).trans (h.amp i)⟩

theorem Respects.power (h : e.Respects) (i) : b.power (e.wave i) = a.power i :=
  congrArg (· ^ 2) (h.amp i)

end InAlbum
end

/-! ## Some tools for proving assembly and restriction -/

namespace Book.Seams
open ZoomCalc Function
open scoped ZoomCalc.Tablet

variable {A B : Type} {f : A ↪ B}

theorem unpush (m : Ink B) (h : ∀ i ∈ m, i.2 ∈ Set.range f) :
    ∃ n : Ink A, n.push f = m := by
  induction m using Multiset.induction with
  | empty => exact ⟨0,rfl⟩
  | cons i m ih =>
    obtain ⟨u,b⟩ := i
    obtain ⟨a,rfl⟩ : b ∈ Set.range f := h (u,b) (by simp)
    obtain ⟨n,rfl⟩ := ih (fun _ hi => h _ (Multiset.mem_cons_of_mem hi))
    exact ⟨(u,a) ::ₘ n, Ink.push_cons ..⟩

theorem unpush_word (w : Word B) (h : ∀ i ∈ w.support, i ∈ Set.range f) :
    ∃ z : Word A, z.push f = w := by
  have ⟨m,hm⟩ := unpush (f:=f) w.ink (by
    rintro ⟨u,i⟩ hi
    refine h i (Finsupp.mem_support_iff.mpr (fun e => ?_))
    rw [Word.mem_ink,e,mul_zero] at hi
    exact lt_irrefl _ hi)
  exact ⟨m.word,by rw [← Word.word_push,hm,Word.word_ink]⟩

theorem support_back {w : Word A} {i} (h : i ∈ (w.push f).support) : i ∈ Set.range f :=
  by_contradiction (fun g => Finsupp.mem_support_iff.mp h (w.push_out g))

theorem support_iff (w : Word A) (i) : f i ∈ (w.push f).support ↔ i ∈ w.support := by
  rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff,Word.push_apply f.injective]

theorem simple {w : Word A} (h : ∀ i, |w i| ≤ 1) (i : B) : |w.push f i| ≤ 1 := by
  by_cases hr : i ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hr
    rw [Word.push_apply f.injective]
    exact h i
  rw [Word.push_out _ hr]; simp

variable [Zoom] {a b : Book} {e : InBook a b} (he : e.Respects)
include he

theorem counts (w) (c) : b.count (w.push e.wave) c = a.count w c := by
  rw [count,count,Word.ink_push e.wave.injective,Ink.push,Multiset.countP_map]
  simp [he.weight, Multiset.countP_eq_card_filter]

theorem locked (z) : b.locks (z.push e.lock) = (a.locks z).push e.wave := by
  rw [locks,locks,← Word.dot_one_map _ e.wave,Word.push_dot,Word.dot_dot]
  exact Word.dot_congr _ fun i _ => by rw [Word.dot_one_map,he.lock]

variable [Request] [Design] [Forecast] {s : Stage}

theorem loc {m} : b.Local s (m.push e.wave) ↔ a.Local s m := by
  simp [Local,he.pitch]

end Book.Seams

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
