module

public import OAI.Geometry.PlaneColoring.Tiles.Snapshot

/-!
# Tiles

From a snapshot, take the monochromatic connected components on the grid.
Each tile carries tokens representing its stamps (comparison rows).

The main principle here: the witness profile and the comparison against
any non-light token are constant on a tile, even though the comparison row
may vary. In particular two tokens carried by a single tile compare near.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Tiles.Snapshot

open Function Grid Relation Set

variable {P : Post} {C : Carrier P} {δ : ℝ} (S : Snapshot C δ)

/-- Setoid of components for a symmetric relation. -/
def components {α : Type} (r : α → α → Prop) (h : ∀ ⦃x y⦄, r x y → r y x) : Setoid α where
  r := ReflTransGen r
  iseqv := by
    refine ⟨fun _ => .refl, ?_, ReflTransGen.trans⟩
    intro x y hc
    induction hc with
    | refl => exact .refl
    | tail _ e ih => exact (.trans (.single (h e)) ih)

def mono (v w : V) : Prop :=
  Adj v w ∧ P.color (S.tok v) = P.color (S.tok w)

def monoComponents : Setoid V :=
  components S.mono (fun _ _ h => ⟨h.1.symm, h.2.symm⟩)

/-- Monochromatic tile. -/
def Tile := Quotient S.monoComponents

def tile : V → S.Tile := Quotient.mk _

def label : S.Tile → Color :=
  Quotient.lift (fun v => P.color (S.tok v)) (by
    intro v w h
    change ReflTransGen S.mono v w at h
    induction h with
    | refl => rfl
    | tail _ e ih => exact ih.trans e.2)

def pos (v : V) := S.h (pt v)

/-- Tile carries representative of a stamp (comparison row). -/
def Carries (T : S.Tile) (s : P.Token) : Prop :=
  ∃ v, S.tile v = T ∧ S.B.b s = S.B.b (S.tok v)

def Center (T : S.Tile) : Prop :=
  ∃ c, S.Carries T c ∧ P.Center c

def Near (T U : S.Tile) : Prop :=
  ∀ ⦃s t⦄, S.Carries T s → S.Carries U t → S.B.b s t = true

variable {v w : V} {T U : S.Tile} {s t c : P.Token}

theorem tile_iff : S.tile v = S.tile w ↔ ReflTransGen S.mono v w :=
  Quotient.eq

theorem tile_eq (h : Adj v w) (e : S.label (S.tile v) = S.label (S.tile w)) :
    S.tile v = S.tile w :=
  S.tile_iff.mpr (.single ⟨h,e⟩)

theorem tile_face {f : Face} {i j}
    (e : S.label (S.tile (f.vert i)) = S.label (S.tile (f.vert j))) :
    S.tile (f.vert i) = S.tile (f.vert j) := by
  rcases eq_or_ne i j with rfl|h
  · rfl
  exact S.tile_eq (f.adj_any h) e

theorem tile_conn (h : S.tile v = S.tile w) :
    ReflTransGen (fun x y => Adj x y ∧ S.tile x = S.tile y) v w :=
  ReflTransGen.mono (r := S.mono)
    (fun _ _ e => ⟨e.1, S.tile_eq e.1 e.2⟩) _ _ (S.tile_iff.mp h)

theorem tile_surj : Surjective S.tile := Quotient.mk_surjective

theorem carries_tok (v) : S.Carries (S.tile v) (S.tok v) :=
  ⟨_, rfl, rfl⟩

theorem carries_rep (f i) : S.Carries (S.tile (f.vert i)) (S.rep f i) :=
  ⟨_, rfl, S.row f i⟩

theorem exists_carries (T) : ∃ s, S.Carries T s := by
  obtain ⟨v,rfl⟩ := S.tile_surj T
  exact ⟨_, S.carries_tok v⟩

variable {S} in
theorem Carries.color (h : S.Carries T s) : P.color s = S.label T := by
  obtain ⟨_,rfl,e⟩ := h
  change _ = P.color _
  apply S.B.color
  rw [e, S.B.diag]

theorem rep_color (f i) : P.color (S.rep f i) = S.label (S.tile (f.vert i)) :=
  (S.carries_rep f i).color

theorem tile_induction (Q : P.Token → Prop)
    (row : ∀ ⦃s t⦄, S.B.b s = S.B.b t → Q s → Q t)
    (aa : ∀ ⦃s t J⦄, P.AA s t J → Q s → Q t)
    (hs : S.Carries T s) (ht : S.Carries T t) (base : Q s) : Q t := by
  obtain ⟨v,rfl,ev⟩ := hs
  obtain ⟨w,h,ew⟩ := ht
  apply row ew.symm
  clear ew
  rw [eq_comm, S.tile_iff] at h
  induction h with
  | refl => exact row ev base
  | tail _ hm ih =>
    obtain ⟨⟨f,i,rfl,rfl⟩,he⟩ := hm
    apply row (S.row f _)
    have start := row (S.row f i).symm ih
    rcases eq_or_ne (S.rep f i) (S.rep f (i+1)) with e|e
    · exact e ▸ start
    obtain ⟨_,ha⟩ := P.edge_aa (C.edge (S.rep_mem ..) (S.rep_mem ..) e)
      (by rw [S.rep_color, S.rep_color]; exact he)
    exact aa ha start

theorem tile_row (hs : S.Carries T s) (ht : S.Carries T t) (hl : P.Light s) :
    S.B.b s = S.B.b t :=
  S.tile_induction (fun u => S.B.b s = S.B.b u)
    (fun _ _ e h => h.trans e)
    (fun _ _ _ ha h => (P.aa_not_light ha ((S.B.light_congr h).mp hl)).elim) hs ht rfl

theorem tile_witness {J} (hs : S.Carries T s) (ht : S.Carries T t)
    (hl : P.Witness s J) : P.Witness t J := by
  rwa [← S.B.witness_congr (S.tile_row hs ht ⟨_,hl⟩)]

/-- Constancy against a non-light stamp. -/
theorem tile_bit (hs : S.Carries T s) (ht : S.Carries T t)
    {u : P.Token} (hl : ¬P.Light u) :
    S.B.b s u = S.B.b t u := by
  refine S.tile_induction (fun x => S.B.b s u = S.B.b x u)
    (fun _ _ e h => h.trans (congrFun e _)) ?_ hs ht rfl
  intro x y _ ha h
  rw [h, S.B.symm x, S.B.symm y]
  exact S.B.edge_same hl (P.aa_edge ha) (P.aa_color ha)

theorem tile_profile {x y J} (hs : S.Carries T s) (ht : S.Carries T t) (ha : P.AA x y J) :
    S.B.b s x = S.B.b t x :=
  S.tile_bit hs ht (P.aa_not_light ha)

theorem near_refl (T) : S.Near T T := by
  intro s t hs ht
  by_cases h : P.Light t
  · rw [← S.tile_row ht hs h, S.B.diag]
  rw [S.tile_bit hs ht h, S.B.diag]

theorem near_symm (h : S.Near T U) : S.Near U T :=
  fun _ _ hs ht => (S.B.symm ..).trans (h ht hs)

theorem near_label (h : S.Near T U) : S.label T = S.label U := by
  obtain ⟨s,hs⟩ := S.exists_carries T
  obtain ⟨t,ht⟩ := S.exists_carries U
  rw [← hs.color, ← ht.color]
  exact S.B.color (h hs ht)

theorem locate_carries (v : V) :
    ∃ s x, P.Pos s x ∧ S.Carries (S.tile v) s ∧ dist (S.pos v) x < 2*δ := by
  obtain ⟨f,i,h,_⟩ := adj_horiz v
  rw [← h]
  exact ⟨_, _, C.position (S.rep_mem f i), S.carries_rep f i, S.site_near f i⟩

theorem locate (v : V) : ∃ t x, P.Pos t x ∧ P.color t = S.label (S.tile v) ∧
    dist (S.pos v) x < 2*δ := by
  obtain ⟨_,_,hp,hc,h⟩ := S.locate_carries v
  exact ⟨_,_,hp,hc.color,h⟩

theorem dist_bound {x y} (hv : dist (S.pos v) x < 2*δ) (hw : dist (S.pos w) y < 2*δ)
    (h : dist x y ≤ 1+δ) : dist (S.pos v) (S.pos w) ≤ 1 + 5*δ := by
  rw [dist_comm] at hw
  linarith [dist_triangle4 (S.pos v) x y (S.pos w)]

theorem near_dist (h : S.Near (S.tile v) (S.tile w)) :
    dist (S.pos v) (S.pos w) ≤ 1 + 5*δ := by
  obtain ⟨_,_,ps,hs,hv⟩ := S.locate_carries v
  obtain ⟨_,_,pt,ht,hw⟩ := S.locate_carries w
  exact S.dist_bound hv hw (S.B.pos_bound (h hs ht) ps pt)

theorem finite_fiber (T) : {v | S.tile v = T}.Finite := by
  obtain ⟨v,rfl⟩ := S.tile_surj T
  have hc := S.h.isCompact_preimage.mpr (isCompact_closedBall (S.pos v) (1 + 5*δ))
  apply (finite_touching hc.isBounded).subset
  intro w (hw : S.tile w = S.tile v)
  exact ⟨_, S.near_dist (by rw [hw]; exact S.near_refl _), pt_mem_box w⟩

/-! ### Wheel centers -/

theorem center_token (hc : P.Center c) (h : S.Carries T c) (hs : S.Carries T s) : s = c :=
  (S.B.center_near hc).mp (S.near_refl _ h hs)

variable {S} in
theorem Carries.center_iff (hs : S.Carries T s) : P.Center s ↔ S.Center T := by
  constructor
  · exact fun h => ⟨_,hs,h⟩
  · rintro ⟨_,h,hc⟩
    rwa [S.center_token hc h hs]

/-- Sampled boxes meeting a wheel center give one entire tile. -/
theorem center_tile (hc : P.Center c) (h : S.Carries T c) (h' : S.Carries U c) :
    T = U := by
  obtain ⟨v,rfl⟩ := S.tile_surj T
  obtain ⟨w,rfl⟩ := S.tile_surj U
  let K := S.h.symm '' C.sites c
  have hk : IsPreconnected K :=
    (C.center_connected hc).isPreconnected.image _ S.h.symm.continuous.continuousOn
  have hit (u) : S.tok u = c ↔ ∃ x ∈ K, x ∈ box u := by
    rw [S.center_box hc]
    constructor
    · rintro ⟨x,hx,hm⟩
      exact ⟨_, ⟨_, hm, S.h.symm_apply_apply _⟩, hx⟩
    · rintro ⟨_,⟨y,hy,rfl⟩,hx⟩
      exact ⟨_, hx, by rw [S.h.apply_symm_apply]; exact hy⟩
  refine box_induction hk (fun u => S.tile v = S.tile u)
    ((hit _).mp (S.center_token hc h (S.carries_tok v)))
    ((hit _).mp (S.center_token hc h' (S.carries_tok w))) ?_ rfl
  rintro i j a ⟨x,hx,hi,hj⟩ e
  refine e.trans (S.tile_eq a ?_)
  exact congrArg P.color (((hit _).mpr ⟨x,hx,hi⟩).trans ((hit _).mpr ⟨x,hx,hj⟩).symm)

theorem center_near (hc : S.Center T) (h : S.Near T U) : T = U := by
  obtain ⟨c,ht,hc⟩ := hc
  obtain ⟨u,hu⟩ := S.exists_carries U
  exact S.center_tile hc ht (((S.B.center_near hc).mp (h ht hu)) ▸ hu)

theorem center_locate (hc : P.Center c) {x} (hp : P.Pos c x) :
    ∃ v, S.Carries (S.tile v) c ∧ dist (S.pos v) x < 2*δ := by
  obtain ⟨y,rfl,hy⟩ := C.center_pos hc hp
  obtain ⟨v,hv⟩ := exists_box (S.h.symm y)
  have e := (S.center_box hc v).mpr ⟨_,hv,by simpa using hy⟩
  refine ⟨v, by rw [← e]; exact S.carries_tok _, ?_⟩
  have h := S.mesh ((dist_le_of_mem_box hv).trans (by norm_num))
  rw [S.h.apply_symm_apply, dist_comm] at h
  exact (dist_triangle _ y _).trans_lt
    ((add_lt_add h (S.close y)).trans_eq (two_mul δ).symm)

theorem center_exists (hc : P.Center c) : ∃ T, S.Carries T c := by
  obtain ⟨_,h,_⟩ := S.center_locate hc (P.exists_pos c).choose_spec
  exact ⟨_, h⟩

/-- Center tile. -/
def hub (hc : P.Center c) : S.Tile := (S.center_exists hc).choose

theorem carries_hub (hc : P.Center c) : S.Carries (S.hub hc) c :=
  (S.center_exists hc).choose_spec

theorem hub_iff (hc : P.Center c) (hs : S.Carries T s) : T = S.hub hc ↔ s = c := by
  constructor
  · rintro rfl
    exact S.center_token hc (S.carries_hub hc) hs
  · rintro rfl
    exact S.center_tile hc hs (S.carries_hub hc)

theorem center_hub (hc : P.Center c) : S.Center (S.hub hc) :=
  (S.carries_hub hc).center_iff.mp hc

end OAI.Geometry.PlaneColoring.Tiles.Snapshot
