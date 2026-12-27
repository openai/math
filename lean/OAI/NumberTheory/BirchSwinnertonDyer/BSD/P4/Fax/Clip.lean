module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Spot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Postal.Results

/-!
# At a stamp

Moving to a stamp node from an activating route.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat Msg Node Tile

variable {C : Context} {W : WX C} {m : Msg} {ℓ : Nat.Primes}
  {b : m.Bind ℓ} {R : Reel W b} {n : ℕ}
variable {i j : W.I} {E : Cut Seam} {t : W.T}
open Postal

def Reel.clip (R : Reel W b) (n) (i j : W.I) (t : W.T) (a : Cut ℝ)
    (s : Stamp m.p) : Node R n :=
  ⟨s.page (R.det n) i j a,R.tw n t⟩

structure Live (i j : W.I) (E : Cut Seam) (t : W.T) : Prop where
  pair : Pair i j
  route : Route i j E
  border : Border t j E.val.nu

variable [Subsingleton W.α] {s : Stamp m.p} {a K : Cut ℝ}

namespace Route

variable (r : Route i j E)
include r

def booth (m : Msg) (t : W.T) (a : Cut ℝ) : Tile W := ⟨r.joint m a,t⟩

lemma board (m : Msg) (a) : (m.groove i t a).Up (r.booth m t a) :=
  (r.reach m a).turn t

lemma from_depart (g : Bridges m.p E a K) :
    (m.groove j t K).Up (r.booth m t a) :=
  (r.bridge m g).turn t

lemma shut {w} (l : w ≤ a) :
    (r.booth m t a).Up (r.booth m t w) :=
  (r.shorten m l).turn t

/-- Activation. -/
lemma activate [Nonempty W.α] (h : Live i j E t) (m : Msg) (a) {w} (c : Centered i w) :
    (r.board (t := t) m a).Iso w :=
  r.bright h.pair h.border c m a

lemma page (h : s.E ≤ E) :
    ((r.joint m a).page (R.v n)).Edge (s.page (R.det n) i j a) := by
  rw [Page.Edge,r.page_joint]
  apply Sense.restr_of_le
  intro d hd
  rcases List.mem_cons.mp hd with rfl|hd
  · exact ⟨_,.tail _ (.head _),(LegTwist.pair i j).monotone' (show s.E.val ≤ _ from h)⟩
  cases List.mem_singleton.mp hd
  exact ⟨_,List.mem_cons_self,
    OrderHomClass.mono (STw.ordPin _ i) (smul_le_smul_of_nonneg_left (Pole.sector_le _ _) a.2)⟩

lemma to_clip (h : s.E ≤ E) :
    ((r.booth m t a).node R n).Up (R.clip n i j t a s) :=
  (r.page h).turn _

private lemma from_full :
    (R.clip n i j t a (full m.p E)).Up ((r.booth m t a).node R n) := by
  apply Page.Edge.turn
  change Page.Edge _ ((r.joint ..).page _)
  rw [Page.Edge,r.page_joint]
  change (R.det n).Restr [STw.ordPin ℓ i (mask (p := m.p) a ⊤),_] _
  have eq : mask (p := m.p) a ⊤ = m.depthCut a :=
    Subtype.ext (by rw [mask]; simp)
  rw [eq]
  exact Sense.restr _ (List.Perm.swap ..).subset

lemma clip_left (h : s.E ≤ E) : (R.win n i t a).Up (R.clip n i j t a s) :=
  (r.board m a).see.via (r.to_clip h)

lemma clip_right (h : s.E ≤ E) (g : Bridges m.p E a K) :
    (R.win n j t K).Up (R.clip n i j t a s) :=
  (r.from_depart g).see.via (r.to_clip h)

end Route

omit [Subsingleton W.α] in
private lemma fades_iff {u : Node R n} {w} (p : Page (R.v n).sense)
    (h : u.Up ⟨p,u.t⟩) (x : u.Val w) :
    Page.Fades (p := u.pg) x p ↔ Van x (Node.mk p u.t) := by
  have k : u.pg.Edge p := fun z => QSlot.Step.self.mp (h.turn.step z)
  exact ⟨fun f => ⟨h,f k⟩, fun v _ => v.choose_spec⟩

lemma Live.van [Nonempty W.α] (g : Live i j E t) {test : Stamp m.p → Prop}
    (d : Detect (R.det n) i j E a test) (x : (R.win n i t a).Val 1)
    (h : ∀ s, s.E ≤ E → test s → Van x (R.clip n i j t a s)) :
    x = 0 := by
  apply (g.route.board m a).inj (g.route.activate g m a (centered_one i))
  have v : Van x (R.clip n i j t a (full m.p E)) := by
    apply (fades_iff _ (g.route.clip_left le_rfl) x).mp
    exact d (u := (R.win n i t a).pg) x (fun s le k =>
      (fades_iff _ (g.route.clip_left le) x).mpr (h s le k))
  rw [map_zero]
  exact (v.up g.route.from_full).choose_spec

lemma Live.ext [Nonempty W.α] (g : Live i j E t) {test : Stamp m.p → Prop}
    (d : Detect (R.det n) i j E a test) {x y : (R.win n i t a).Val 1}
    (h : ∀ s, s.E ≤ E → test s → Meet x y (R.clip n i j t a s)) :
    x = y :=
  sub_eq_zero.mp (g.van d _ (fun s le k => by
    obtain ⟨u,_,e⟩ := h s le k
    exact ⟨u,by rw [map_sub,e,sub_self]⟩))

section
omit [Subsingleton W.α]

lemma Live.drift (g : Live i j E t) (m : Msg) (a) :
    Live i j E (t + m.drift i a) :=
  ⟨g.pair,g.route,g.border.bump g.pair.ne _ _⟩

lemma Reel.short {w} (le : w ≤ a) :
    (R.clip n i j t a s).Up (R.clip n i j t w s) :=
  (Page.head_restr _ _ (a := mask a s.V) (b := mask w s.V) (by
    change (mask w s.V).val ≤ _
    exact smul_le_smul_of_nonneg_right (α := ℝ)
      le (Pole.sector_nonneg _ _))).turn _

lemma Reel.bump {u} (le : t ≤ u) :
    (R.clip n i j t a s).Up (R.clip n i j u a s) :=
  .up _ ((R.tw n).monotone le)

lemma Reel.pin_fee (i : W.I) (d : Cut Pole) :
    (R.tw n).lin (monoCut i d).val = (STw.ordPin ℓ i d).val :=
  congrArg Subtype.val (W.tw_pinCut ..)

lemma Reel.drift (i : W.I) (t : W.T) (a : Cut ℝ) :
    R.tw n (t + m.drift i a.val) =
      R.tw n t + (STw.ordPin ℓ i (m.depthCut a)).val := by
  rw [TMap.add, ← R.pin_fee]; rfl

lemma Reel.kills (s : Stamp m.p) :
    (R.det n).Killed (R.clip n i j t a s).pg.ps
      (STw.ordPin ℓ i (m.depthCut a)) :=
  ((R.det n).killed List.mem_cons_self).mono
    (OrderHomClass.mono _ (smul_le_smul_of_nonneg_left (Pole.sector_le _ _) a.2))

end
lemma early_zero {k : W.I} (x : (R.win n k t K).Val 1)
    (p : (R.win n k t K).Up (R.clip n i j (t + m.drift i a.val) a s)) :
    Van x (R.clip n i j (t + m.drift i a.val) a s) :=
  ⟨p,p.zero (Reel.kills s) (R.drift i t a).ge x⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
