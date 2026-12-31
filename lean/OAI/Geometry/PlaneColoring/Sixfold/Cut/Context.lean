module

public import OAI.Geometry.PlaneColoring.Sixfold.Cut.Sets

/-!
# Context reasoning, summaries, and symmetry

A context specifies the presence/absence of certain world markers.
`Lost` says the context is impossible. For a world fitting the context
we can constrain the set of actual words: it avoids some sets (`Ban`),
is contained in others (`Top`). And, conversely, we use upper bounds on
actuality to infer stronger contexts. Marker tests on worlds use
summaries on word sets, as do supply tests on clusters (used later).

For symmetry, it suffices to transport negative facts. To pull a fact back
from the image, the context should imply the target after the symmetry
(`Maps`). We will also need images of word sets (`Moves`).
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Sixfold.Cut.Db
variable (d : Db)

def Most (s : S) (m : Mark) : Prop :=
  ∀ w ∈ d.words s, sub (mark (raw w)) m

def Plus (i j k : U) : Prop := d.mask k = d.mask i ||| d.mask j

def Maps (z : Sy) (k q : K) : Prop :=
  ∀ W, d.fits k W → d.fits q (z.world W)

def Moves (z : Sy) (s t : S) : Prop :=
  ∀ w, w ∈ d.words s ↔ z.wordPerm w ∈ d.words t

def Missing (k : K) (s : S) : Prop :=
  ∀ W, d.fits k W → ¬ W.actual ⊆ d.words s

def Ban (k : K) (s : S) : Prop :=
  ∀ W, d.fits k W → ¬ d.hit W.actual s

/-! ### Summaries -/

theorem mostEmpty : d.Most 0 0 := by simp only [Most, d.words_zero]; simp

theorem mostOne (s w) (h : d.One s w) : d.Most s (mark w) := by
  intro u hu
  rw [One] at h
  rw [h, Set.mem_singleton_iff] at hu
  subst u
  rw [Equiv.apply_symm_apply]
  exact sub.refl _

theorem mostSplit (s x y p q) (e : d.Split s x y)
    (a : d.Most x p) (b : d.Most y q) : d.Most s (p ||| q) := by
  intro w hw
  rw [e.1] at hw
  rcases hw with h | h
  · exact (a w h).trans (sub_or_left ..)
  · exact (b w h).trans (sub_or_right ..)

private theorem world_most {s m} (h : d.Most s m) {W : World} (a : W.actual ⊆ d.words s) :
    sub (worldMark W) m := by
  rw [sub_mark]
  intro p hp
  obtain ⟨w,hw,hp⟩ := (bit_worldMark_exists W p).mp hp
  exact sub_mark.mp (h w (a hw)) p hp

theorem plusIntro (i j k)
    (h : d.mask k = d.mask i ||| d.mask j) : d.Plus i j k := h

theorem upperEmpty (i) : d.Upper 0 i := by simp only [Upper, d.words_zero]; simp

theorem upperOne (s w i) (h : d.One s w) (e : d.mask i = supply w) :
    d.Upper s i := by
  intro u hu
  rw [One] at h
  rw [h, Set.mem_singleton_iff] at hu
  subst u
  rw [Equiv.apply_symm_apply,e]
  exact sub.refl _

theorem upperSplit (s x y i j k) (e : d.Split s x y)
    (a : d.Upper x i) (b : d.Upper y j) (p : d.Plus i j k) : d.Upper s k := by
  intro w hw
  rw [e.1] at hw
  rw [Plus] at p
  rw [p]
  rcases hw with h | h
  · exact (a w h).trans (sub_or_left ..)
  · exact (b w h).trans (sub_or_right ..)

/-! ### Symmetries -/

theorem mapsIntro (z k q)
    (p : sub (d.pos q) (Sy.moveMark z (d.pos k)))
    (n : sub (d.neg q) (Sy.moveMark z (d.neg k))) :
    d.Maps z k q := by
  intro W h
  rw [fits, ← z.moveMark_worldMark]
  exact ⟨p.trans ((z.sub_moveMark ..).mpr h.1),
    ((z.disj_moveMark ..).mpr h.2).mono_left n⟩

theorem movesEmpty (z) : d.Moves z 0 0 :=
  fun _ => by rw [d.words_zero]; simp

theorem movesOne (z s t w) (a : d.One s w)
    (b : d.One t (Sy.moveWord z w)) : d.Moves z s t := by
  intro u
  obtain ⟨v,rfl⟩ := raw.surjective w
  unfold One at a b
  rw [a,b,z.moveWord_raw]
  simp

theorem movesSplit (z s x y t u v)
    (a : d.Split s x y) (b : d.Split t u v)
    (l : d.Moves z x u) (r : d.Moves z y v) : d.Moves z s t := by
  intro w
  rw [a.1,b.1]
  exact or_congr (l w) (r w)

/-! ### Possibilities under markers -/

theorem contextGet (k) : d.Context k (d.pos k) (d.neg k) := ⟨rfl,rfl⟩

theorem impliesRaw (k q) (p : sub (d.pos q) (d.pos k)) (n : sub (d.neg q) (d.neg k)) :
    d.Implies k q :=
  fun _ h => ⟨p.trans h.1, h.2.mono_left n⟩

theorem impliesMost (k s m q) (t : d.Top k s) (b : d.Most s m)
    (p : d.pos q = d.pos k) (n : disj (d.neg q) m) :
    d.Implies k q := by
  intro W h
  rw [fits,p]
  exact ⟨h.1, (n.symm.mono_left (world_most d b (t W h))).symm⟩

theorem topWeaken (k q s) (i : d.Implies k q) (t : d.Top q s) : d.Top k s :=
  fun W h => t W (i W h)

theorem lostImplies (k q) (i : d.Implies k q) (l : d.Lost q) : d.Lost k :=
  fun W h => l W (i W h)

theorem lostMove (z k q) (m : d.Maps z k q) (l : d.Lost q) : d.Lost k :=
  fun W h => l _ (m W h)

theorem missingEmpty (k) : d.Missing k 0 := by
  intro W _ e
  rw [d.words_zero] at e
  obtain ⟨w,hw⟩ := W.actual_nonempty
  exact e hw

theorem missingMost (k s m) (h : d.Most s m) (b : ¬ sub (d.pos k) m) : d.Missing k s :=
  fun _ f t => b (f.1.trans (world_most d h t))

theorem lostMissing (k s) (t : d.Top k s) (h : d.Missing k s) : d.Lost k :=
  fun W f => h W f (t W f)

theorem lostSplit (k i p n)
    (a : d.Context p (d.pos k ||| singletonBit i) (d.neg k))
    (b : d.Context n (d.pos k) (d.neg k ||| singletonBit i))
    (l : d.Lost p) (r : d.Lost n) : d.Lost k := by
  intro W h
  by_cases hw : bit (worldMark W) (paletteOf i)
  · apply l W
    rw [fits, a.1, a.2]
    refine ⟨or_sub h.1 (sub_mark.mpr ?_), h.2⟩
    intro q hq
    rwa [((bit_singleton ..).mp hq)]
  · apply r W
    rw [fits, b.1, b.2]
    refine ⟨h.1, disj_mark.mpr ?_⟩
    intro q hq
    rw [bit_or, bit_singleton] at hq
    rcases hq with hq | rfl
    · exact disj_mark.mp h.2 q hq
    · exact hw

theorem banConflict (k s w) (a : d.One s w) (b : ¬ disj (d.neg k) (mark w)) :
    d.Ban k s := by
  intro W h
  rintro ⟨v,hv,vs⟩
  unfold One at a
  rw [a, Set.mem_singleton_iff] at vs
  have miss := (h.2.symm.mono_left (mark_sub_world hv)).symm
  apply b
  rwa [vs,Equiv.apply_symm_apply] at miss

theorem banTop (k s x) (t : d.Top k s) (a : d.Apart s x) : d.Ban k x := by
  intro W h
  rintro ⟨w,hw,wx⟩
  exact Set.disjoint_left.mp a (t W h hw) wx

theorem banSplit (k s x y) (e : d.Split s x y)
    (a : d.Ban k x) (b : d.Ban k y) : d.Ban k s := by
  intro W h
  rintro ⟨w,hw,ws⟩
  rw [e.1] at ws
  rcases ws with wx|wy
  · exact a W h ⟨w,hw,wx⟩
  · exact b W h ⟨w,hw,wy⟩

theorem banMove (k s z q t) (m : d.Maps z k q)
    (v : d.Moves z s t) (b : d.Ban q t) : d.Ban k s := by
  intro W h
  rintro ⟨w,hw,ws⟩
  exact b _ (m W h) ⟨_, (z.actual W w).mpr hw, (v w).mp ws⟩

theorem topTrim (k s x y) (e : d.Split s x y)
    (t : d.Top k s) (b : d.Ban k y) : d.Top k x := by
  intro W h w hw
  have ws := t W h hw
  rw [e.1] at ws
  exact ws.resolve_right fun wy => b W h ⟨w,hw,wy⟩

/-- Datalog terminal. -/
def Goal : Prop := World → False

theorem done (k) (l : d.Lost k) (e : d.Context k 0 0) : Goal := by
  intro W
  apply l W
  rw [fits, e.1, e.2]
  simp [sub,disj]
