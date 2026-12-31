module

public import OAI.Geometry.Langlands.EF.Shrink.Motion.Tokens
public import OAI.Geometry.Langlands.EF.Shrink.FusionAPI

/-!
# EF Shrink: stage dictionary

Show all token-layer fields factor through cell memos, uniformly across
plays. For records and fused fields we use fusion locality and enlarge the
radius (to match **decoded** records even with illegal tokens). Then
construct our transition kit.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Motion

set_option autoImplicit false

open Page
open scoped Classical

variable {s : Scale} {u k p d d' z : ℕ}
variable {H : Shape d k d' z} {S : Schema s d (u+k)}

variable {J : Recipe H S} {r : ℕ}

/-- The dictionary address at a cell. -/
def Play.memo (w : Play J p) (r) (c : Cell s → Token s H) :=
  w.M.memo r w.x c

def Coincide (r : ℕ) (w w' : Play J p) (c c' : Cell s → Token s H)
    (v v' : Cell s) : Prop :=
  w.memo r c v = w'.memo r c' v'

/-- The pair of a fine label and a token. -/
def Play.pair (w : Play J p) (c : Cell s → Token s H) (v : Cell s) :=
  (w.x v, c v)

/-- Condition at corresponding vertices: agree on all copies. -/
def Agree (w w' : Play J p) (c c' : Cell s → Token s H)
    (u : w.G.V) (u' : w'.G.V) : Prop :=
  ∀ a, w.pair c (w.M.loc (u, a)) = w'.pair c' (w'.M.loc (u', a))

section Locality

variable {w w' : Play J p} {c c' : Cell s → Token s H} {v v' : Cell s}

namespace Coincide

theorem symm (e : Coincide r w w' c c' v v') : Coincide r w' w c' c v' v := Eq.symm e

theorem patch (e : Coincide r w w' c c' v v') :
    w.M.patch r v.1 = w'.M.patch r v'.1 :=
  congrArg Prod.fst e

theorem pair (e : Coincide r w w' c c' v v') (i) :
    w.pair c (((w.M.gather r).src (v, i)).1) =
      w'.pair c' (((w'.M.gather r).src (v', i)).1) :=
  congrFun (congrArg Prod.snd e) i

theorem token (e : Coincide r w w' c c' v v') : c v = c' v' := by
  have h := e.pair .self
  rw [Scene.gather_self, Scene.gather_self] at h
  exact congrArg Prod.snd h

/-- At two live cells this gives base nearness for agreement. -/
theorem near {i : w.G.Old} {i' : w'.G.Old}
    (e : Coincide r w w' c c' (w.M.loc i) (w'.M.loc i')) :
    Base.Near (G := w.G) (H := w'.G) r (Agree w w' c c') i.1 i'.1 :=
  Match.near e.patch (fun a a' => w.pair c a = w'.pair c' a') e.pair

theorem tile_near (e : Coincide r w w' c c' v v')
    (i : H.pat.events.Key) {t : w.Event} {t' : w'.Event}
    (ht : w.tiles.slot t = (v,i)) (ht' : w'.tiles.slot t' = (v',i)) :
    H.pat.events.Near r (Agree w w' c c') t t' := by
  obtain ⟨rfl, hk⟩ := Prod.mk.inj ht
  obtain ⟨rfl, hk'⟩ := Prod.mk.inj ht'
  exact ⟨hk.trans hk'.symm, e.near⟩

theorem site_near {o : H.New w.G} {o' : H.New w'.G}
    (e : Coincide r w w' c c' (w.sites.slot o) (w'.sites.slot o')) :
    H.out.Near r (Agree w w' c c') o o' :=
  ⟨(spot_match _ _ (Drawing.code H).injective e.patch).key, e.near⟩

theorem digit {o : H.New w.G} {o' : H.New w'.G}
    (e : Coincide r w w' c c' (w.sites.slot o) (w'.sites.slot o')) :
    ((w.decode c).2 o).val = ((w'.decode c').2 o').val :=
  w.sites.decode_eq w'.sites rfl (congrArg Prod.snd e.token)

private theorem tile_present (le : presence H.pat.events ≤ r)
    (e : Coincide r w w' c c' v v') (i)
    (h : (v,i) ∈ Set.range w.tiles.slot) :
    (v',i) ∈ Set.range w'.tiles.slot := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
  obtain ⟨t', hv, hm⟩ := spot_transfer _ (fun _ => 0) le t v' e.patch
  exact ⟨t', Prod.ext hv.symm hm.key.symm⟩

theorem tile_iff (le : presence H.pat.events ≤ r) (e : Coincide r w w' c c' v v') (i) :
    (v,i) ∈ Set.range w.tiles.slot ↔ (v',i) ∈ Set.range w'.tiles.slot :=
  ⟨e.tile_present le i, e.symm.tile_present le i⟩

theorem site_iff (le : presence H.out ≤ r) (e : Coincide r w w' c c' v v') :
    v ∈ Set.range w.sites.slot ↔ v' ∈ Set.range w'.sites.slot :=
  spot_range_iff _ (Drawing.code H) le e.patch

end Coincide

/-- Decoded record slots at corresponding events agree, including votes. -/
structure Synced (w w' : Play J p) (c c' : Cell s → Token s H)
    (t : w.Event) (t' : w'.Event) : Prop where
  count : w.tiles.count t = w'.tiles.count t'
  token : ((w.decode c).1 t).val = ((w'.decode c').1 t').val
  vote : Play.vote (H.stamp (w.decode c).1 t) = Play.vote (H.stamp (w'.decode c').1 t')

private abbrev Req (H : Shape d k d' z) :=
  Σ i, (H.pat.tile i).Dem → ℕ

private theorem vote_eq (J : Recipe H S) {x x' : Req H}
    (e : x = x') {i : Fin ((J.R x.1).records x.2)} {j : Fin ((J.R x'.1).records x'.2)}
    (h : i.val = j.val) :
    Play.vote ((J.R x.1).stamp x.2 i) = Play.vote ((J.R x'.1).stamp x'.2 j) := by
  cases e
  cases Fin.ext h
  rfl

private theorem synced {t : w.Event} {t' : w'.Event}
    (h : Agree w w' c c' (H.pat.events.root t) (H.pat.events.root t'))
    (eqd : H.demandSpec w.y t = H.demandSpec w'.y t') :
    Synced w w' c c' t t' := by
  have cnt : w.tiles.count t = w'.tiles.count t' :=
    congrArg (fun x : Req H => (J.R x.1).records x.2) eqd
  have ek : H.pat.events.key t = H.pat.events.key t' := congrArg Sigma.fst eqd
  have ec : c (w.cell t) = c' (w'.cell t') := congrArg Prod.snd (h 0)
  have token : ((w.decode c).1 t).val = ((w'.decode c').1 t').val := by
    refine w.tiles.decode_eq w'.tiles cnt ?_
    change (c (w.cell t)).1 (H.pat.events.key t) = _
    rw [ec, ek]
    rfl
  exact ⟨cnt, token, vote_eq J eqd token⟩

/-- Assuming radius large enough for event synchronization and presence. -/
theorem Coincide.consistent (ev : presence H.pat.events ≤ r) (out : presence H.out ≤ r)
    (sync : ∀ {t t'}, H.pat.events.Near r (Agree w w' c c') t t' →
      Synced w w' c c' t t')
    (e : Coincide r w w' c c' v v') :
    (w.legal c v, w.stat c v) = (w'.legal c' v', w'.stat c' v') := by
  apply Prod.ext
  · have bt (i) : w.tiles.bound (v,i) = w'.tiles.bound (v',i) :=
      w.tiles.pad_eq w'.tiles _ _ _ (e.tile_iff ev i)
        (fun _ _ h h' => (sync (e.tile_near i h h')).count)
    have bs : w.sites.bound v = w'.sites.bound v' :=
      w.sites.pad_eq w'.sites _ _ _ (e.site_iff out) (fun _ _ _ _ => rfl)
    change w.legal c v = w'.legal c' v'
    simp only [Play.legal, e.token, bt, bs]
  · change w.stat c v = w'.stat c' v'
    funext i
    unfold Play.stat
    split
    · refine w.sites.pad_eq w'.sites _ _ _ (e.site_iff out) ?_
      rintro o o' rfl rfl
      exact e.digit
    · exact Finset.sum_congr rfl (fun k _ =>
        w.tiles.pad_eq w'.tiles _ _ _ (e.tile_iff ev k)
          (fun _ _ h h' => congrFun (sync (e.tile_near k h h')).vote i))

/-- To upgrade the relation reduce radius and check the new relation
at roots of smaller near pairs. -/
private theorem upgrade {G G' : Base d k} {P Q : G.V → G'.V → Prop}
    {n m : ℕ} {u : G.V} {u' : G'.V}
    (h : Base.Near r P u u') (le : n+m ≤ r)
    (hq : ∀ {v v'}, Base.Near m P v v' → Q v v') :
    Base.Near n Q u u' := by
  refine ⟨Base.view_mono (by omega) h.view, ?_⟩
  intro t v v' a b
  exact hq (h.follow ((Nat.add_le_add_right t.bound _).trans le) a b)

end Locality

/-! ## Building the dictionary -/

/-- Kit specialized to this recipe. -/
abbrev Register (_ : Recipe H S) (p r : ℕ) :=
  Kit S p r d' H.PinSlot (Token s H)

/-- Family of output tables: one for each outcome, placement and site. -/
abbrev Art (J : Recipe H S) (p : ℕ) :=
  (w : Play J p) → w.Outcome → Bool → H.New w.G →
    (H.PinSlot × S.P → Wire) → Table d'

/-- Agreement of a kit with the intended fields, on realized memos. For
the output dictionary fields we only require agreement on actual sites
and encoded outcomes. -/
structure Describes (T : Art J p) (K : Register J p r) : Prop where
  draws (w : Play J p) (b) :
    (w.M.render (K.paint b)).Draws w.M.loc w.sites.slot (H.rot b w.G)
      (H.send b w.G) (H.pinSlot b w.G)
  legal (w : Play J p) (c v) : K.legal (w.memo r c v) ↔ w.legal c v
  stat (w : Play J p) (c v) : K.stat (w.memo r c v) = w.stat c v
  width (w : Play J p) (q b o i) :
    K.width (b, w.memo r (w.encode q) (w.sites.slot o)) i = H.outWidth q.1 b (o,i)
  table (w : Play J p) (q b o) :
    K.table (b, w.memo r (w.encode q) (w.sites.slot o)) = T w q b o

private theorem lookup {X C I V : Type} (E : X → Type)
    (key : (x : X) → C → E x → I) (val : (x : X) → C → E x → V)
    (P : V → Prop) (off : V) (po : P off) (pv : ∀ x c e, P (val x c e))
    (congr : ∀ {x y c d e f}, key x c e = key y d f → val x c e = val y d f) :
    ∃ g : I → V, (∀ i, P (g i)) ∧ ∀ x c e, g (key x c e) = val x c e := by
  have h (i : I) : ∃ v, P v ∧ ∀ x c e, key x c e = i → v = val x c e := by
    by_cases hit : ∃ x c e, key x c e = i
    · obtain ⟨x, c, e, rfl⟩ := hit
      exact ⟨_, pv x c e, fun _ _ _ eq => congr eq.symm⟩
    · exact ⟨off, po, fun x c e eq => False.elim (hit ⟨x, c, e, eq⟩)⟩
  choose g pg hg using h
  exact ⟨g, pg, fun x c e => hg _ x c e rfl⟩

/-- Output fields, before lookup. -/
private def emit (T : Art J p) (w : Play J p) (c) (o : H.New w.G) (b : Bool) :=
  ((fun i => H.outWidth (w.decode c).1 b (o,i)), T w (w.decode c) b o)

variable {v cap : ℕ}

theorem Recipe.Stock.out (stock : J.Stock r v cap) (w : Play J p) (q : w.Q) (b a) :
    H.outWidth q b a ≤ s.f * v := by
  by_cases h : a ∈ Set.range (H.release b w.G)
  · obtain ⟨e, rfl⟩ := h
    rw [Shape.outWidth_release]
    exact stock.width w q _
  · rw [Shape.outWidth_zero _ _ _ _ h]
    exact Nat.zero_le _

/-- Have a usable kit. -/
def Displayable (T : Art J p) (r v : ℕ) : Prop :=
  ∃ K : Register J p r, Describes T K ∧ K.target.Fits v ∧ (∀ m i, K.stat m i ≤ s.b^100)

private theorem fits {s : Scale} {d u : ℕ} (S : Schema s d u) (v : ℕ)
    (pins : Nat.card S.P ≤ v) (states : Nat.card S.X ≤ 2^v)
    (width : ∀ x i, S.width x i ≤ s.f*v) : S.Fits v :=
  ⟨by rwa [← Nat.card_eq_fintype_card], by rwa [← Nat.card_eq_fintype_card], width⟩

private theorem displayable_of_local (T : Art J p) (stock : J.Stock r v cap)
    (ready : Drawing.Ready H r)
    (tern : ∀ w q b o pins x y, |T w q b o pins x y| ≤ 1)
    (cell : ∀ {w w' : Play J p} {c c' a a'}, Coincide r w w' c c' a a' →
      (w.legal c a, w.stat c a) = (w'.legal c' a', w'.stat c' a'))
    (site : ∀ {w w' : Play J p} {c c' o o'},
      Coincide r w w' c c' (w.sites.slot o) (w'.sites.slot o') →
      emit T w c o = emit T w' c' o') :
    Displayable T r v := by
  obtain ⟨g, pg, hg⟩ := lookup (fun _ => Cell s)
    (fun w : Play J p => w.memo r)
    (fun w c a => (w.legal c a, w.stat c a))
    (fun u => ∀ i, u.2 i ≤ s.b^100) (False, fun _ => 0)
    (fun _ => Nat.zero_le _) stock.stat cell
  obtain ⟨f, pf, hf⟩ := lookup (fun w : Play J p => H.New w.G)
    (fun w c o => w.memo r c (w.sites.slot o)) (emit T)
    (fun u => ∀ b, (∀ i, (u b).1 i ≤ s.f*v) ∧ (∀ pins x y, |(u b).2 pins x y| ≤ 1))
    (fun _ => (fun _ => 0, fun _ _ _ => 0))
    (fun _ => ⟨fun _ => Nat.zero_le _, fun _ _ _ => show |(0:ℤ)| ≤ 1 from by decide⟩)
    (fun w _ _ b => ⟨fun _ => stock.out w _ b _, tern w _ b _⟩)
    site
  let K : Register J p r := {
    paint := Drawing.paint H _ p _
    valid := Drawing.valid H ready
    legal := fun m => (g m).1
    stat := fun m => (g m).2
    width := fun y => (f y.2 y.1).1
    table := fun y => (f y.2 y.1).2
    ternary := fun y => (pf y.2 y.1).2 }
  refine ⟨K, ?_, ?_, pg⟩
  · refine ⟨fun w b => Drawing.draws H ready b w.M,
      fun w c a => iff_of_eq (congrArg Prod.fst (hg w c a)),
      fun w c a => congrArg Prod.snd (hg w c a), ?_, ?_⟩
    · intro w q b o i
      change (f _ b).1 i = _
      rw [hf, emit, Play.decode_encode]
    · intro w q b o
      change (f _ b).2 = _
      rw [hf, emit, Play.decode_encode]
  · exact fits K.target v stock.pins stock.states (fun y => (pf y.2 y.1).1)

/-! ## Applying fusion -/

/-- Old tables with local pin argument. -/
def Play.table (w : Play J p) (i : w.G.Old) :=
  S.table (w.x (w.M.loc i))

variable (F : Fusion H)

/-- Fused tables with digit choice; pins reindexed. -/
def art (J : Recipe H S) (p : ℕ) : Art J p :=
  fun w q b o pins => F.table w.table q.1 b o (q.2 o) (Function.curry pins)

/-- Enough radius for all fields. -/
def radius : ℕ :=
  Drawing.radius H + presence H.pat.events + 2*F.radius

section Sync

variable {w w' : Play J p} {c c' : Cell s → Token s H}

private theorem width_agree {i i'} (h : Agree w w' c c' i i') :
    Shape.WidthAgree w.y w'.y i i' :=
  fun a t => congrArg (fun x => S.width x t) (congrArg Prod.fst (h a))

/-- On agreeing neighborhoods, demand widths agree by fusion; this lets
the record tokens synchronize after decoding. -/
theorem sync {t : w.Event} {t' : w'.Event}
    (h : H.pat.events.Near F.radius (Agree w w' c c') t t') :
    Synced w w' c c' t t' :=
  synced h.root.here (F.demand ⟨h.key, h.root.imp (fun _ _ => width_agree)⟩)

private theorem fuse_agree {i : w.G.V} {i' : w'.G.V}
    (h : Base.Near (G := w.G) (H := w'.G) F.radius (Agree w w' c c') i i') :
    H.FuseAgree w.table (w.decode c).1 w'.table (w'.decode c').1 i i' where
  width := width_agree h.here
  table a := congrArg S.table (congrArg Prod.fst (h.here a))
  record := by
    rintro t t' rfl rfl hk
    exact (sync F ⟨hk, h⟩).token

private theorem emit_eq {o : H.New w.G} {o' : H.New w'.G}
    (e : Coincide (radius F) w w' c c' (w.sites.slot o) (w'.sites.slot o')) :
    emit (art F J p) w c o = emit (art F J p) w' c' o' := by
  have n := e.site_near
  funext b
  have rad : F.radius + F.radius ≤ radius F := by unfold radius; omega
  have near : H.out.Near F.radius (H.FuseAgree w.table (w.decode c).1
      w'.table (w'.decode c').1) o o' :=
    ⟨n.key, upgrade n.root rad (fuse_agree F)⟩
  obtain ⟨table, width⟩ := F.locality b near
  unfold emit
  refine Prod.ext (funext width) ?_
  change (art F J p) _ _ _ _ = _
  funext pins
  simp only [art, table, e.digit]

end Sync

theorem displayable (stock : J.Stock (radius F) v cap) (p : ℕ) :
    Displayable (art F J p) (radius F) v := by
  have ready := Drawing.ready H (r := radius F) (by unfold radius; omega)
  have rad : F.radius ≤ radius F := by unfold radius; omega
  refine displayable_of_local (art F J p) stock ready
    (fun _ _ _ _ _ _ _ => F.ternary ..) ?_ (emit_eq F)
  intro w w' c c' a a' e
  exact e.consistent (by unfold radius; omega) ready.presence
    (fun h => sync F (h.mono rad))

end Motion

end OAI.Geometry.Langlands.EF.Shrink
