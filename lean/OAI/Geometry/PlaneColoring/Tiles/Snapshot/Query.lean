module

public import OAI.Geometry.PlaneColoring.Tiles.Snapshot.Centers
public import OAI.Geometry.PlaneColoring.Tiles.Snapshot.Immunity

/-!
# Querying a system with a dart

For a token, the **query** at a junction is its comparison with the
witnessing token of the matching color. We prove a single propagation
lemma for both the system diameter bound and the edge-face rule.
The query of the initial token of a dart is constant on a system, if

* the dart's colors occur in that system, and either
* the dart starts in that system, or
* the dart is through.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Tiles.Snapshot

open Function Grid Relation Set

variable {P : Post} {C : Carrier P} {δ : ℝ} (S : Snapshot C δ)

theorem shared_color {I : Finset Color} (h : I.card ≤ 3) {a b c d}
    (ha : a ∈ I) (hb : b ∈ I) (hne : a ≠ b) (hc : c ∈ I) (hd : d ∈ I) (hne' : c ≠ d) :
    (a = c ∨ a = d) ∨ (b = c ∨ b = d) := by
  by_contra! hn
  have hsub : ({a,b,c,d} : Finset Color) ⊆ I := by simp [Finset.insert_subset_iff, ha,hb,hc,hd]
  have hcard := (Finset.card_le_card hsub).trans h
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hn
  simp [hne,hne',h₁,h₂,h₃,h₄] at hcard

open Classical in
def query (j : S.J) (s : P.Token) : Bool :=
  if h : ∃ i, P.color s = S.label (S.region j i) then S.B.b s (S.wit j h.choose) else false

/-- Dart can query a system. -/
structure Probe (R : S.Sys) (d : S.D) : Prop where
  src : S.label (S.src d) ∈ S.triple R
  tgt : S.label (S.tgt d) ∈ S.triple R
  valid : S.sys d.1 = R ∨ S.Through d

variable {j k : S.J} {d : S.D} {s : P.Token} {R : S.Sys}

theorem selfProbe (d : S.D) : S.Probe (S.sys d.1) d :=
  ⟨S.label_mem .., S.label_mem .., .inl rfl⟩

theorem query_eq {i} (h : P.color s = S.label (S.region j i)) :
    S.query j s = S.B.b s (S.wit j i) := by
  have hh : ∃ i, P.color s = S.label (S.region j i) := ⟨_, h⟩
  rw [query, dite_eq_left hh, S.color_inj _ (hh.choose_spec.symm.trans h)]

theorem query_wit {i r} (h : S.label (S.region j i) = S.label (S.region k r)) :
    S.query k (S.wit j i) = S.B.b (S.wit j i) (S.wit k r) :=
  S.query_eq ((S.wit_color ..).trans h)

theorem query_back (hj : S.sys d.1 = R)
    (hs : ∀ a ∈ S.triple R, Safe P s a)
    (h : P.color s = S.label (S.src d) ∨ P.color s = S.label (S.tgt d)) :
    S.query d.1 s = S.query (S.back d).1 s := by
  subst R
  rcases h with h|h
  · have h' : P.color s = S.label (S.tgt (S.back d)) := by rwa [S.tgt_back]
    rw [S.query_eq h, S.query_eq h', S.B.symm,
      S.back_bit d (hs _ (S.label_mem ..)), S.B.symm]
  · have h' : P.color s = S.label (S.src (S.back d)) := by rwa [S.src_back]
    rw [S.query_eq h, S.query_eq h', S.B.symm,
      S.back_bit' d (hs _ (S.label_mem ..)), S.B.symm]

namespace Probe
variable {S}

theorem safe_src (h : S.Probe R d) (a) (ha : a ∈ S.triple R) :
    Safe P (S.wit d.1 d.2) a := by
  rcases h.valid with rfl|hd
  · exact (S.occurs ..).safe (S.carries_wit ..) ha
  exact hd.link.active.safe (S.carries_wit ..) a

theorem safe_tgt (h : S.Probe R d) (a) (ha : a ∈ S.triple R) :
    Safe P (S.wit d.1 (d.2+1)) a := by
  rcases h.valid with rfl|hd
  · exact (S.occurs ..).safe (S.carries_wit ..) ha
  exact hd.link.symm.active.safe (S.carries_wit ..) a

theorem mismatch (h : S.Probe R d) (hj : S.sys j = R)
    {i r} (hi : S.label (S.src d) = S.label (S.region j i))
    (hr : S.label (S.tgt d) = S.label (S.region j r))
    (hn : S.query j (S.wit d.1 d.2) ≠ S.query j (S.wit d.1 (d.2+1))) :
    P.Shares (S.wit d.1 d.2) (S.wit d.1 (d.2+1)) (S.wit j i) (S.wit j r) := by
  rw [S.query_wit hi, S.query_wit hr] at hn
  have hi' := hi.trans (S.wit_color ..).symm
  have hr' := hr.trans (S.wit_color ..).symm
  rcases h.valid with e|hd
  · have he := S.sys_colors (e.trans hj.symm)
    have hne : P.color (S.wit d.1 d.2) ≠ P.color (S.wit d.1 (d.2+1)) := by
      rw [S.wit_color,S.wit_color]
      exact S.dart_ne d
    exact S.controls.tri (S.colors_card d.1) (S.hasColors _)
      (by rw [he]; exact S.hasColors j)
      (S.wit_mem ..) (S.wit_mem ..) hne (S.wit_mem ..) (S.wit_mem ..)
      ((S.wit_color ..).trans hi') ((S.wit_color ..).trans hr') hn
  · have hne : i ≠ r := by
      rintro rfl; exact S.dart_ne d (hi.trans hr.symm)
    exact S.immunity hd (S.wit_edge j hne) hi'.symm hr'.symm hn

theorem agrees (h : S.Probe R d) (hj : S.sys j = R) (hk : S.sys k = R) (hne : j ≠ k) :
    S.query j (S.wit d.1 d.2) = S.query j (S.wit d.1 (d.2+1)) := by
  subst R
  obtain ⟨i,hi⟩ := (S.mem_colors ..).mp h.src
  obtain ⟨r,hr⟩ := (S.mem_colors ..).mp h.tgt
  have no (i) (hc : P.Center (S.wit j i)) : False :=
    hne (S.center_single ((S.carries_wit ..).center_iff.mp hc) hk.symm)
  by_contra hn
  rcases h.mismatch rfl hi.symm hr.symm hn with ⟨hc,e⟩|⟨hc,e⟩
  · exact no i (by rwa [← e])
  · exact no r (by rwa [← e])

/-- The query at the initial token of a probe is constant in the system. -/
theorem const (h : S.Probe R d) (hj : S.sys j = R) (hk : S.sys k = R) :
    S.query j (S.wit d.1 d.2) = S.query k (S.wit d.1 d.2) := by
  refine S.sys_induction (fun k => S.query j _ = S.query k _) hj rfl ?_ hk
  intro e he hb ih
  rw [ih]
  have hu : S.label (S.src e) ∈ S.triple R := by rw [← he]; exact S.label_mem ..
  have hv : S.label (S.tgt e) ∈ S.triple R := by rw [← he]; exact S.label_mem ..
  rcases shared_color (S.triple_card _).le h.src h.tgt (S.dart_ne d) hu hv (S.dart_ne e) with a|a
  · exact S.query_back he h.safe_src (by rw [S.wit_color]; exact a)
  · rw [h.agrees he hb (S.back_ne e).symm, h.agrees hb he (S.back_ne e)]
    exact S.query_back he h.safe_tgt (by rw [S.wit_color]; exact a)

end Probe

/-! ### Pure bound -/

theorem sys_near (h : S.sys j = S.sys k) {i r}
    (he : S.label (S.region j i) = S.label (S.region k r)) :
    S.B.b (S.wit j i) (S.wit k r) = true := by
  have hq : S.query j (S.wit j i) = S.query k (S.wit j i) :=
    (S.selfProbe (j,i)).const rfl h.symm
  rw [← S.query_wit he, ← hq, S.query_wit (k := j) (r := i) rfl, S.B.diag]

theorem site_dist (h : S.sys j = S.sys k) :
    dist (C.proj (S.site j.1)) (C.proj (S.site k.1)) ≤ 1 + δ := by
  obtain ⟨_,he⟩ := (S.mem_colors k (S.label (S.region j 0))).mp
    (by rw [← S.sys_colors h]; exact S.label_mem ..)
  exact S.B.pos_bound (S.sys_near h he.symm) (C.position (S.wit_mem ..))
    (C.position (S.wit_mem ..))

theorem sys_dist (h : S.sys j = S.sys k) (i r) :
    dist (S.pos (j.1.vert i)) (S.pos (k.1.vert r)) ≤ 1 + 5 * δ :=
  S.dist_bound (S.site_near ..) (S.site_near ..) (S.site_dist h)

/-! ### Edge-face rule -/

theorem query_near (hd : S.Through d) {i}
    (ha : S.Active (S.region j i)) (he : S.label (S.src d) = S.label (S.region j i)) :
    S.Near (S.src d) (S.region j i) ↔ S.query j (S.wit d.1 d.2) = true := by
  rw [S.query_wit he]
  exact S.near_active hd.link.active ha (S.carries_wit ..) (S.carries_wit ..)

theorem compare_left {T U X Y} (h : S.Link T U) (hu : S.label U ∈ S.triple R)
    (hx : S.Occurs R X) (hy : S.Occurs R Y) (ha : S.Active X) (hb : S.Active Y)
    (he : S.label T = S.label X) (he' : S.label T = S.label Y)
    (hn : S.Near T X) : S.Near T Y := by
  obtain ⟨d,hd,rfl,rfl⟩ := h
  have hp : S.Probe R d := ⟨by rw [he]; exact hx.mem, hu, .inr hd⟩
  obtain ⟨j,hj,i,rfl⟩ := hx
  obtain ⟨k,hk,r,rfl⟩ := hy
  rwa [S.query_near hd hb he', ← hp.const hj hk, ← S.query_near hd ha he]

theorem compare {T U X Y} (h : S.Link T U)
    (hx : S.Occurs R X) (hy : S.Occurs R Y) (ha : S.Active X) (hb : S.Active Y)
    (he : S.label T = S.label X) (he' : S.label U = S.label Y)
    (hn : S.Near T X) (hf : ¬S.Near U Y) :
    S.Center T ∧ T = X := by
  suffices hc : S.Center T from ⟨hc, S.center_near hc hn⟩
  obtain ⟨d,hd,rfl,rfl⟩ := h
  have hp : S.Probe R d :=
    ⟨by rw [he]; exact hx.mem, by rw [he']; exact hy.mem, .inr hd⟩
  obtain ⟨j,hj,i,rfl⟩ := hx
  obtain ⟨k,rfl,r,rfl⟩ := hy
  obtain ⟨a,hc⟩ := (S.mem_colors ..).mp hp.src
  rw [S.query_near hd ha he, hp.const hj rfl] at hn
  rw [S.near_active hd.link.symm.active hb (S.carries_wit ..) (S.carries_wit ..)] at hf
  have hm : S.query k (S.wit d.1 d.2) ≠ S.query k (S.wit d.1 (d.2+1)) := by
    rw [hn, S.query_wit he']
    exact Ne.symm hf
  rcases hp.mismatch rfl hc.symm he' hm with ⟨hc,_⟩|⟨_,eq⟩
  · exact (S.carries_wit ..).center_iff.mp hc
  · exact (hf (by rw [eq, S.B.diag])).elim

end OAI.Geometry.PlaneColoring.Tiles.Snapshot
