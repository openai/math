module

public import OAI.Geometry.PlaneColoring.Cover.CarrierBuild.CenterLocations
public import OAI.Geometry.PlaneColoring.Cover.Surgery.CarrierSpokes

/-!
# Tracking junctions around each boss

All triple junctions at a boss are corner-disk junctions of jumps
with neighbor arcs. They are each realized at a unique site, and admit
Cartesian charts around the site.
-/

@[expose] public section
noncomputable section
open Set Filter _root_.Topology
namespace OAI.Geometry.PlaneColoring.Cover.CarrierBuild
open CornerDisk

variable {H : Cover} {P : Post} {G : H.Surgery P} {δ : ℝ} {i j : ℤ}

/-- `i` jump index, `j` neighboring arc index. -/
def Next (i j : ℤ) : Prop := j = i-1 ∨ j = i+1

lemma Next.wide (h : Next i j) (W : Wheel H) :
    W.label j ∈ H.wide (W.vert i).x := by
  rw [W.wide]
  rcases h with rfl|rfl <;> simp

lemma Next.corner (h : Next i j) (G : H.Surgery P) (W : Wheel H) :
    G.corner (W.vert i).x (W.label j) = G.arc W j := by
  rcases h with rfl|rfl
  · exact (G.wheel_corner W i).2.2.2
  · exact (G.wheel_corner W i).2.2.1

lemma boss_ne_jump (G : H.Surgery P) (W : Wheel H) (i) :
    G.boss W ≠ G.jump W i :=
  P.edge_ne ((G.edge_boss W).mpr (Or.inl (mem_range_self _)))

lemma boss_ne_arc (G : H.Surgery P) (W : Wheel H) (i) :
    G.boss W ≠ G.arc W i :=
  P.edge_ne ((G.edge_boss W).mpr (Or.inr (mem_range_self _)))

lemma one_wide [H.SignatureRules] {v q a b} (hv : H.Crown v) (hq : H.Legal v q)
    (ha : a ∈ q) (hb : b ∈ q) (ha' : a ∈ H.wide v) (hb' : b ∈ H.wide v) : a = b := by
  by_contra h
  have e : ({a,b} : Palette) = H.wide v :=
    Finset.eq_of_subset_of_card_le
      (Finset.insert_subset ha' (Finset.singleton_subset_iff.mpr hb'))
      (by simp [h,hv.wide_card])
  exact (hv.legal_iff.mp hq).2
    (e ▸ Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))

namespace Final

variable [H.Shapes] [H.SignatureRules]
  (F : Final G δ) (W : Wheel H) {x : ℂ} {t u : P.Token}

lemma vertex_token (e : F.radial.proj x = (W.vert i).x)
    (ht : t ∈ F.pal x) (hne : G.boss W ≠ t) :
    t = G.jump W i ∨ ∃ j, Next i j ∧ t = G.arc W j := by
  obtain ⟨h,eq⟩ := F.vertex_read W e ht
  have hm := ((F.atVertex W i).legal x).subset h
  simp only [(W.vert i).crown.mem_iff_pairs,W.narrow,W.wide,
    Finset.mem_insert,Finset.mem_singleton] at hm
  obtain ⟨hc,hj,hp,hm'⟩ := G.wheel_corner W i
  rcases hm with (ha|ha)|(ha|ha) <;> rw [ha] at eq
  · exact (hne (hc.symm.trans eq)).elim
  · exact Or.inl (eq.symm.trans hj)
  · exact Or.inr ⟨_,Or.inl rfl,eq.symm.trans hm'⟩
  · exact Or.inr ⟨_,Or.inr rfl,eq.symm.trans hp⟩

lemma classify (hb : G.boss W ∈ F.pal x) (ht : t ∈ F.pal x) (hu : u ∈ F.pal x)
    (hbt : G.boss W ≠ t) (hbu : G.boss W ≠ u) (htu : t ≠ u) :
    ∃ i j, Even i ∧ Next i j ∧ F.radial.proj x = (W.vert i).x ∧
      ((t = G.jump W i ∧ u = G.arc W j) ∨ (u = G.jump W i ∧ t = G.arc W j)) := by
  have hc := F.triple_center hb ht hu hbt hbu htu (G.boss_center W)
  obtain ⟨k,hk⟩ := wheel_vertex W hc (F.boss_loc W hb hc)
  obtain ⟨i,hi,hik⟩ := Surgery.exists_even W k
  have e : F.radial.proj x = (W.vert i).x := by rw [W.vert_eq.mpr hik,hk]
  rcases F.vertex_token W e ht hbt with rfl|⟨j,hj,rfl⟩ <;>
    rcases F.vertex_token W e hu hbu with rfl|⟨l,hl,rfl⟩
  · exact (htu rfl).elim
  · exact ⟨i,l,hi,hl,e,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨i,j,hi,hj,e,Or.inr ⟨rfl,rfl⟩⟩
  · have h := (F.vertex_read W e ht).1
    have h' := (F.vertex_read W e hu).1
    rw [G.arc_color] at h h'
    have he := one_wide (W.vert i).crown ((F.atVertex W i).legal x)
      h h' (hj.wide W) (hl.wide W)
    exfalso; apply htu
    rw [← hj.corner G W,he,hl.corner]

lemma located (hb : G.boss W ∈ F.pal x) (hi : G.jump W i ∈ F.pal x)
    (hj : G.arc W j ∈ F.pal x) : F.radial.proj x = (W.vert i).x := by
  obtain ⟨k,l,_,_,e,h⟩ := F.classify W hb hi hj (boss_ne_jump G W i)
    (boss_ne_arc G W j) (G.jump_ne_arc W i j)
  rcases h with h|h
  · rw [W.vert_eq.mpr ((G.jump_eq W).mp h.1)]
    exact e
  · exact (G.jump_ne_arc W i l h.2).elim

lemma meet_iff (h : Next i j) :
    (G.boss W ∈ F.pal x ∧ G.jump W i ∈ F.pal x ∧ G.arc W j ∈ F.pal x) ↔
    ((F.atVertex W i).south ∈ (F.atVertex W i).pal x ∧
     W.label i ∈ (F.atVertex W i).pal x ∧ W.label j ∈ (F.atVertex W i).pal x) := by
  rw [F.south]
  constructor
  · rintro ⟨hb,hi,hj⟩
    have e := F.located W hb hi hj
    exact ⟨G.boss_color W ▸ (F.vertex_read W e hb).1,
      G.jump_color W i ▸ (F.vertex_read W e hi).1,
      G.arc_color W j ▸ (F.vertex_read W e hj).1⟩
  · rintro ⟨hb,hi,hj⟩
    rw [← (G.wheel_corner W i).1, ← (G.wheel_corner W i).2.1, ← h.corner G W]
    exact ⟨(F.vertex_write W hb).2, (F.vertex_write W hi).2, (F.vertex_write W hj).2⟩

lemma junction (h : Next i j) :
    ∃! x, G.boss W ∈ F.pal x ∧ G.jump W i ∈ F.pal x ∧ G.arc W j ∈ F.pal x := by
  simp only [F.meet_iff W h]
  exact (F.atVertex W i).junction (by rw [W.narrow,F.south]) (h.wide W)

lemma cross (h : Next i j) (hb : G.boss W ∈ F.pal x)
    (hi : G.jump W i ∈ F.pal x) (hj : G.arc W j ∈ F.pal x) :
    Cross (fun y t => t ∈ F.pal y) x (G.boss W) (G.jump W i) (G.arc W j) := by
  obtain ⟨hb',hi',hj'⟩ := (F.meet_iff W h).mp ⟨hb,hi,hj⟩
  obtain ⟨hd,hc⟩ := (F.atVertex W i).cross
    (by rw [W.narrow,F.south]) (h.wide W) hb' hi' hj'
  rw [F.south] at hc
  rw [← (G.wheel_corner W i).1, ← (G.wheel_corner W i).2.1, ← h.corner G W]
  refine hc.map (G.corner (W.vert i).x) ?_
  filter_upwards [Metric.isOpen_ball.eventually_mem (Metric.mem_ball.mpr hd)] with y hy t
  have hv := vertex_corner W i
  rw [F.on_disk hv ((F.radial.disk_iff hv).mp (Metric.mem_ball.mp hy).le)]
  exact ⟨fun ⟨a,ha,e⟩ => ⟨a,ha,e.symm⟩, fun ⟨a,ha,e⟩ => ⟨a,ha,e.symm⟩⟩

lemma wedge {c} (hc : P.Center c) (hb : c ∈ F.pal x)
    (ht : t ∈ F.pal x) (hu : u ∈ F.pal x)
    (hbt : c ≠ t) (hbu : c ≠ u) (htu : t ≠ u) :
    Post.Junction F.pal x c t u ∨ Post.Junction F.pal x c u t := by
  obtain ⟨W,rfl⟩ := G.center_range hc
  obtain ⟨i,j,_,h,_,h'⟩ := F.classify W hb ht hu hbt hbu htu
  rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact F.cross W h hb ht hu
  · exact (F.cross W h hb hu ht).symm

lemma consecutive (k : ℤ) :
    ∃! x, G.boss W ∈ F.pal x ∧
      G.spoke W k ∈ F.pal x ∧ G.spoke W (k+1) ∈ F.pal x := by
  rcases Int.even_or_odd k with hk|hk
  · simp only [G.even_spoke W hk,G.odd_spoke W (hk.add_odd odd_one)]
    exact F.junction W (Or.inr rfl)
  · simp only [G.odd_spoke W hk,G.even_spoke W (hk.add_odd odd_one)]
    have h : Next (k+1) k := Or.inl (by omega)
    simpa only [and_comm] using F.junction W h

lemma pair (hb : G.boss W ∈ F.pal x) (ht : t ∈ F.pal x) (hu : u ∈ F.pal x)
    (hbt : G.boss W ≠ t) (hbu : G.boss W ≠ u) (htu : t ≠ u) :
    ∃ k, (t = G.spoke W k ∧ u = G.spoke W (k+1)) ∨
      (u = G.spoke W k ∧ t = G.spoke W (k+1)) := by
  obtain ⟨i,j,hi,h,_,h'⟩ := F.classify W hb ht hu hbt hbu htu
  rcases h with rfl|rfl
  · refine ⟨i-1,?_⟩
    rw [sub_add_cancel,G.even_spoke W hi,G.odd_spoke W (hi.sub_odd odd_one)]
    exact h'.symm.imp And.symm And.symm
  · refine ⟨i,?_⟩
    rwa [G.even_spoke W hi,G.odd_spoke W (hi.add_odd odd_one)]

end Final

lemma triple_card (W : Wheel H) (i) : (W.triple i).card = 3 := by
  have key : ¬i ≡ i+1 [ZMOD W.period] ∧ ¬i ≡ i+2 [ZMOD W.period] ∧
      ¬i+1 ≡ i+2 [ZMOD W.period] := by
    rcases W.period_cases with h|h <;> rw [h] <;> simp only [Int.ModEq] <;> omega
  rw [WheelBase.triple,Finset.card_insert_of_notMem,Finset.card_pair]
  · rw [Ne,W.label_eq]; exact key.2.2
  · simp [W.label_eq,key]

namespace Final
variable [H.Shapes] [H.Knots] (F : Final G δ)

lemma adapted (W : Wheel H) : (G.star W).Adapted F.pal where
  pair := fun _ _ _ => F.pair W
  junction := F.consecutive W
  shield hp := by
    intro x t ht i j hj hc
    change P.HasColors (F.pal x)
      {P.color (G.spoke W i), P.color (G.spoke W (i+1)), P.color (G.spoke W (i+2))} at hc
    simp only [G.color_spoke] at hc
    obtain ⟨hg,hl,he,_⟩ := F.tri (triple_card W i) hc
    change P.nu (G.spoke W j) t = false
    rw [G.odd_spoke W hj]
    exact G.shield W i j hp hg hl he (F.position ht)

lemma star_exists (c) (hc : P.Center c) : ∃ s : P.Star c, s.Adapted F.pal := by
  obtain ⟨W,rfl⟩ := G.center_range hc
  exact ⟨_,F.adapted W⟩

/-- All required properties of the carrier. -/
def carrier : Carrier P where
  proj := F.proj
  proper := F.proper
  pal := F.pal
  closed := F.closed
  nonempty := F.nonempty
  card := F.card
  position := fun _ _ => F.position
  edge := fun _ _ _ => F.traces.edge
  aa := fun _ _ _ _ => F.aa
  co_live := fun _ _ _ h hs ht _ => F.co_live h hs ht
  tame_tri := fun h _ hq _ => F.tame_tri h hq
  center_connected := fun _ => F.center_connected
  center_pos := fun _ hc _ => F.center_pos hc
  wedge := fun _ hc _ _ _ => F.wedge hc
  star c hc := (F.star_exists c hc).choose
  adapted c hc := (F.star_exists c hc).choose_spec
  dust := F.traces.dust
  closed_dust := F.traces.closed_dust
  isDust_dust := F.traces.dust_ok
  fresh_dust := fun _ => F.traces.fresh_dust
  compare := fun _ h _ => F.traces.compare h

end Final
end OAI.Geometry.PlaneColoring.Cover.CarrierBuild
