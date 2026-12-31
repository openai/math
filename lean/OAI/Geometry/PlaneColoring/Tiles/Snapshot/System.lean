module

public import OAI.Geometry.PlaneColoring.Tiles.Snapshot.Band

/-!
# Systems of pure bands

A band (track with endpoints) is through if its ends have different
triples of colors; otherwise, it is pure. Tiles incident to through
bands are active, hence have no light stamps.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Tiles.Snapshot

open Function Grid Relation Set

variable {P : Post} {C : Carrier P} {δ : ℝ} (S : Snapshot C δ)

def Through (d : S.D) : Prop :=
  S.colors d.1 ≠ S.colors (S.back d).1

def PureAdj (j k : S.J) : Prop :=
  ∃ d, j = d.1 ∧ k = (S.back d).1 ∧ ¬ S.Through d

theorem through_back (d) : S.Through (S.back d) ↔ S.Through d := by
  unfold Through
  rw [S.back_back, ne_comm]

theorem pure_symm {j k} (h : S.PureAdj j k) : S.PureAdj k j := by
  obtain ⟨d,rfl,rfl,hd⟩ := h
  exact ⟨_, rfl, by rw [S.back_back], (S.through_back d).not.mpr hd⟩

/-- Systems of junctions connected by pure bands. -/
def Sys := Quotient (components S.PureAdj (fun _ _ => S.pure_symm))

def sys : S.J → S.Sys := Quotient.mk _

theorem sys_iff {j k} : S.sys j = S.sys k ↔ ReflTransGen S.PureAdj j k :=
  Quotient.eq

theorem sys_surj : Surjective S.sys := Quotient.mk_surjective

def triple : S.Sys → Finset Color :=
  Quotient.lift S.colors (by
    intro j k h
    change ReflTransGen S.PureAdj j k at h
    induction h with
    | refl => rfl
    | tail _ e ih =>
      obtain ⟨d,rfl,rfl,hd⟩ := e
      exact ih.trans (of_not_not hd))

theorem triple_sys (j) : S.triple (S.sys j) = S.colors j := rfl

theorem triple_card (R) : (S.triple R).card = 3 := by
  obtain ⟨j,rfl⟩ := S.sys_surj R
  exact S.colors_card j

theorem sys_colors {j k} (h : S.sys j = S.sys k) : S.colors j = S.colors k :=
  congrArg S.triple h

theorem sys_back (d) (h : ¬ S.Through d) : S.sys (S.back d).1 = S.sys d.1 :=
  (S.sys_iff.mpr (.single ⟨_,rfl,rfl,h⟩)).symm

theorem sys_induction (Q : S.J → Prop) {R j k} (hj : S.sys j = R) (base : Q j)
    (step : ∀ d : S.D, S.sys d.1 = R → S.sys (S.back d).1 = R → Q d.1 → Q (S.back d).1)
    (hk : S.sys k = R) : Q k := by
  subst R
  rw [eq_comm, S.sys_iff] at hk
  induction hk with
  | refl => exact base
  | tail h e ih =>
    obtain ⟨d,rfl,rfl,hd⟩ := e
    have hm := (S.sys_iff.mpr h).symm
    exact step d hm ((S.sys_back d hd).trans hm) ih

def Occurs (R : S.Sys) (T : S.Tile) : Prop :=
  ∃ j, S.sys j = R ∧ ∃ i, S.region j i = T

def Link (T U : S.Tile) : Prop :=
  ∃ d, S.Through d ∧ S.src d = T ∧ S.tgt d = U

def Active (T : S.Tile) : Prop := ∃ U, S.Link T U

variable {R : S.Sys} {T U : S.Tile} {s t : P.Token} {d : S.D}

theorem occurs (j i) : S.Occurs (S.sys j) (S.region j i) := ⟨_, rfl, _, rfl⟩

variable {S}

theorem Occurs.mem (h : S.Occurs R T) : S.label T ∈ S.triple R := by
  obtain ⟨j,rfl,i,rfl⟩ := h
  exact S.label_mem ..

theorem Through.link (h : S.Through d) : S.Link (S.src d) (S.tgt d) :=
  ⟨_, h, rfl, rfl⟩

theorem Link.symm (h : S.Link T U) : S.Link U T := by
  obtain ⟨d,hd,rfl,rfl⟩ := h
  exact ⟨_, (S.through_back d).mpr hd, S.src_back d, S.tgt_back d⟩

theorem Link.active (h : S.Link T U) : S.Active T := ⟨_, h⟩

/-! ### Light avoidance -/

/-- Safe against every AA step with the given companion color. -/
def Safe (P : Post) (s : P.Token) (a : Color) : Prop :=
  ∀ ⦃I⦄, P.Witness s I → a ∉ I

theorem safe_edge (he : P.Edge s t) : Safe P s (P.color t) :=
  fun _ hw => hw.edge he

/-- Any stamp of a tile incident to a junction is safe for all three colors. -/
theorem Occurs.safe (h : S.Occurs R T) (hs : S.Carries T s)
    {a} (ha : a ∈ S.triple R) : Safe P s a := by
  intro I hw
  obtain ⟨j,rfl,i,rfl⟩ := h
  obtain ⟨r,rfl⟩ := (S.mem_colors ..).mp ha
  rw [← S.wit_color]
  have hv := S.tile_witness hs (S.carries_wit j i) hw
  rcases eq_or_ne i r with rfl|hne
  · exact hv.notMem
  exact hv.edge (S.wit_edge j hne)

theorem Occurs.complement (h : S.Occurs R T) (hs : S.Carries T s)
    {I} (hw : P.Witness s I) : S.triple R = Iᶜ := by
  apply Finset.eq_of_subset_of_card_le
  · exact fun _ ha => Finset.mem_compl.mpr (h.safe hs ha hw)
  · rw [S.triple_card, Finset.card_compl, hw.card]
    decide

theorem Active.not_light (ha : S.Active T) (hs : S.Carries T s) : ¬P.Light s := by
  rintro ⟨_,hw⟩
  obtain ⟨_,d,hd,rfl,_⟩ := ha
  have h : S.Occurs (S.sys (S.back d).1) (S.src d) := by
    rw [← S.tgt_back]
    exact S.occurs ..
  exact hd (((S.occurs ..).complement hs hw).trans (h.complement hs hw).symm)

theorem Active.safe (ha : S.Active T) (hs : S.Carries T s) (a) : Safe P s a :=
  fun _ hw => (ha.not_light hs ⟨_,hw⟩).elim

variable (S)

theorem near_active (ha : S.Active T) (hb : S.Active U) (hs : S.Carries T s)
    (ht : S.Carries U t) : S.Near T U ↔ S.B.b s t = true := by
  refine ⟨fun h => h hs ht, ?_⟩
  intro h s' t' hs' ht'
  rwa [S.tile_bit hs' hs (hb.not_light ht'), S.B.symm,
    S.tile_bit ht' ht (ha.not_light hs), S.B.symm]

theorem profile_active {j i I} (ha : S.Active (S.region j i)) (he : P.AA s t I) :
    S.B.b (S.wit j i) s = S.B.b (S.wit j i) t :=
  by_contra fun hn => ha.not_light (S.carries_wit ..) ⟨_, S.B.witness he hn⟩

theorem light {x} (hx : t ∈ C.pal x) (hl : P.Light t)
    (v) (hv : S.h.symm x ∈ box v) : ¬ S.Active (S.tile v) :=
  fun ha => ha.not_light (S.carries_tok v)
    (S.light_box hv (by rw [S.h.apply_symm_apply]; exact ⟨_,hx,hl⟩))

end OAI.Geometry.PlaneColoring.Tiles.Snapshot
