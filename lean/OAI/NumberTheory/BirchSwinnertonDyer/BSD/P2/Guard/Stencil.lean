module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Budget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Spans
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-!
# Pieces of mask decompositions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Set Filter Topology

namespace Guard

open scoped ENNReal Classical

variable {F : Level} {G : Fence}

/-- One horizontal pin or one open interval at one Galois label. -/
inductive Pane (F : Level) (G : Fence)
  | pin (v : Place F)
  | seam (I : Strip F) (slit : G.Slit I)

namespace Pane

def loc (w : Place F) : Pane F G → Place F
  | .pin v => v
  | .seam I _ => I.g • w

def rep : Pane F G → Point F
  | .pin _ => none
  | .seam I _ => some I.mid

def Occupies : Pane F G → Place F → Point F → Prop
  | .pin v, u, none => v = u
  | .seam I _, _, some x => x ∈ I.core
  | _, _, _ => False

lemma occupies_rep (i : Pane F G) (w) : i.Occupies (i.loc w) i.rep := by
  cases i with
  | pin => rfl
  | seam I h => exact I.mid_core h.lt

variable {i j : Pane F G} {v : Place F} {x : Point F}

lemma Occupies.unique (hi : i.Occupies v x) (hj : j.Occupies v x) : i = j := by
  cases i <;> cases j <;> cases x <;> simp only [Occupies] at hi hj <;> try contradiction
  · rw [hi,hj]
  · congr
    rename_i I hI J hJ x
    exact hI.unique hJ hi hj

lemma Occupies.fin {w : FPlace F} {b : F.Time}
    (hi : i.Occupies (b.g • Place.finite w) x) (hx : x ∈ points (orbit w b)) :
    i.loc (.finite w) = b.g • Place.finite w := by
  cases i <;> cases x <;> simp only [Occupies] at hi <;> try contradiction
  · exact hi
  · rw [loc,← hi.2]
    rw [some_mem_points,mem_orbit] at hx
    exact hx.place'.symm

lemma Occupies.arch {w : IPlace F} {g : F.G}
    (hi : i.Occupies (g • Place.infinite w) x) (hx : x ∈ points (chart w g)) :
    i.loc (.infinite w) = g • Place.infinite w := by
  cases i <;> cases x <;> simp only [Occupies] at hi <;> try contradiction
  · exact hi
  · rw [loc,← hi.2]
    exact congrArg Place.infinite ((mem_chart w g).mp (some_mem_points.mp hx))

def piece : Pane F G → ℝ → Rx
  | .pin v, h => h • Rx.ofX (Cell.place F v).pole
  | .seam I _, h => I.panel h

lemma steps (i : Pane F G) {h : ℝ} (hh : 0 ≤ h) : (i.piece h).Steps F := by
  cases i with
  | pin v =>
    have : (Rx.ofX (Cell.place F v).pole).Steps F :=
      ⟨.ofX (Cell.pole_nonneg _) (Cell.isPin_place _ _) (Cell.atLevel _), Profile.Stepped.zero⟩
    exact this.smul hh
  | seam I => exact I.steps_panel hh

lemma depth_piece (i : Pane F G) (h) :
    depth v (i.piece h) x = if i.Occupies v x then h else 0 := by
  cases i <;> cases x <;> simp [piece, Occupies, Strip.panel_down, Pole.down_place]
  · rw [eq_comm (a := v)]
  · simp [Strip.panel]

end Pane

structure Stencil (F : Level) (G : Fence) where
  tiles : Set (Pane F G)
  finite : tiles.Finite
  height : tiles → ℝ
  pos (i) : 0 < height i

namespace Stencil

variable (m : Stencil F G)

abbrev Tiles := ↥m.tiles

instance : Fintype m.Tiles := m.finite.fintype

def ink (A : Set m.Tiles) := ∑ i ∈ A.toFinset, i.val.piece (m.height i)

lemma steps (A) : (m.ink A).Steps F :=
  Rx.Steps.sum fun i _ => i.val.steps (m.pos i).le

lemma depth_ink (A v x) :
    depth v (m.ink A) x =
    ∑ i ∈ A.toFinset, if i.val.Occupies v x then m.height i else 0 := by
  simp only [← Pane.depth_piece]
  cases x <;> simp [ink]

lemma ink_add {A B} (h : Disjoint A B) : m.ink A + m.ink B = m.ink (A ∪ B) := by
  rw [ink,ink,ink,toFinset_union, Finset.sum_union]
  exact Finset.disjoint_left.mpr fun _ ha hb =>
    disjoint_left.mp h (mem_toFinset.mp ha) (mem_toFinset.mp hb)

lemma ink_total (A) : m.ink A + m.ink Aᶜ = m.ink univ := by
  rw [m.ink_add disjoint_compl_right, union_compl_self]

variable {v : Place F} {x : Point F}

lemma pos_iff {A} : 0 < depth v (m.ink A) x ↔ ∃ i ∈ A, i.val.Occupies v x := by
  rw [m.depth_ink, Finset.sum_pos_iff_of_nonneg (fun i _ => by
    split; exact (m.pos i).le; exact le_rfl)]
  refine exists_congr fun i => and_congr mem_toFinset ?_
  split
  · exact iff_of_true (m.pos i) ‹_›
  · exact iff_of_false (lt_irrefl _) ‹_›

private lemma pins_eq {P Q : Rx} (hp : P.Steps F) (hq : Q.Steps F)
    (h : ∀ v : Place F, depth v P none = depth v Q none) : P.pins = Q.pins := by
  refine Prod.ext ?_ (hp.y.trans hq.y.symm)
  change P.x = Q.x
  rw [← hp.pin.pin_eq, ← hq.pin.pin_eq, hp.level.x.pin_eq_ofPlaces,
    hq.level.x.pin_eq_ofPlaces]
  exact congrArg (Pole.ofPlaces F) (Finsupp.ext h)

lemma disjoint (w : Place F) {A B} (h : Disjoint A B) : m.ink A ⊓ m.ink B = 0 := by
  have k := (m.steps A).inf (m.steps B)
  have d (v : Place F) x : depth v (m.ink A ⊓ m.ink B) x = 0 := by
    refine le_antisymm (not_lt.mp fun hd => ?_) (depth_nonneg _ k.nonneg _)
    rw [depth_inf,lt_min_iff,m.pos_iff,m.pos_iff] at hd
    obtain ⟨⟨i,hi,pi⟩,j,hj,pj⟩ := hd
    exact disjoint_left.mp h hi ((show i = j from Subtype.ext (pi.unique pj)).symm ▸ hj)
  exact Rx.toProd_injective (Prod.ext
    (k.level.seam.ext Profile.AtLevel.zero (funext fun x => d w (some x)))
    (pins_eq k .zero fun v => (d v none).trans (depth_zero v none).symm))

section Build

variable (G) (w : Place F)

private def inkHeight (P : Rx) (i : Pane F G) := depth (i.loc w) P i.rep

private lemma inkHeight_finite {P} (hp : P.Steps F) :
    {i | 0 < inkHeight G w P i}.Finite := by
  have s := G.finite_active hp.reg.compact F
  refine ((P.x.finite_support_down F).image Pane.pin |>.union
    (s.dependent_image fun I hi => Pane.seam I hi.1)).subset ?_
  rintro (v|⟨I,hI⟩) hi
  · exact .inl ⟨_, hi.ne',rfl⟩
  · exact .inr ⟨I,⟨hI,hi⟩,rfl⟩

variable {P Q : Rx}

private lemma matches_aux (hp : P.Steps F) (cut : G.Cuts P.seam)
    {A : Set m.Tiles}
    (h : ∀ i : m.Tiles, (if i ∈ A then m.height i else 0) = inkHeight G w P i.val)
    (h0 : ∀ i ∉ m.tiles, inkHeight G w P i = 0) : P.Trim (m.ink A) := by
  have eq (i : Pane F G) {v x} (hi : i.Occupies v x) :
      depth v (m.ink A) x = depth v P x := by
    have e : depth v P x = inkHeight G w P i := by
      cases i <;> cases x <;> simp only [Pane.Occupies] at hi <;> try contradiction
      · subst v; rfl
      · rename_i _ slit _
        exact cut.value slit hi
    rw [e,m.depth_ink]
    by_cases si : i ∈ m.tiles
    · let j : m.Tiles := ⟨i,si⟩
      change _ = inkHeight _ _ _ j.val
      rw [← h j]
      split
      · next hj =>
          rw [Finset.sum_eq_single_of_mem j (mem_toFinset.mpr hj)
            (fun _ _ hk => _root_.ite_eq_right fun hx => hk (Subtype.ext (hi.unique hx |>.symm)))]
          exact _root_.ite_eq_left hi
      · next hj =>
          exact Finset.sum_eq_zero (fun k hk => _root_.ite_eq_right fun hx => hj
            ((show k = j from Subtype.ext (hi.unique hx |>.symm)) ▸ mem_toFinset.mp hk))
    · rw [h0 _ si]
      exact Finset.sum_eq_zero (fun k _ => _root_.ite_eq_right fun hx => si
        ((hi.unique hx |>.symm) ▸ k.property))
  have e := pins_eq (m.steps A) hp (fun v => eq (.pin v) (show v = v from rfl))
  refine ⟨⟨?_,e.le⟩, e,G.ae.mono fun z hz => ?_⟩
  · intro z
    change (m.ink A).seam z ≤ P.seam z
    rw [← (m.steps A).level.seam.down_resTime z, ← hp.level.seam.down_resTime z]
    change depth w (m.ink A) (some (F.resTime z)) ≤ depth w P (some (F.resTime z))
    by_cases pos : 0 < depth w (m.ink A) (some (F.resTime z))
    · obtain ⟨i,_,hi⟩ := m.pos_iff.mp pos
      exact (eq _ hi).le
    · exact (not_lt.mp pos).trans (depth_nonneg _ hp.nonneg _)
  · rw [← (m.steps A).level.seam.down_resTime z, ← hp.level.seam.down_resTime z]
    obtain ⟨I,hI,hi⟩ := Fence.slit (x := F.resTime z) hz
    exact eq (.seam I hI) (v := w) (x := some (F.resTime z)) hi

include w in
lemma build (hp : P.Steps F) (hq : Q.Steps F) (hd : P ⊓ Q = 0)
    (cp : G.Cuts P.seam) (cq : G.Cuts Q.seam) :
    ∃ (m : Stencil F G) (A : Set m.Tiles), P.Trim (m.ink A) ∧ Q.Trim (m.ink Aᶜ) := by
  let n := inkHeight G w
  let m : Stencil F G := {
    tiles := {i | 0 < n (P+Q) i}
    finite := inkHeight_finite G w (hp.add hq)
    height := fun i => n (P+Q) i.val
    pos := fun i => i.property
  }
  let A : Set m.Tiles := {i | 0 < n P i.val}
  have plus i : n (P+Q) i = n P i + n Q i := depth_add _ _
  have pn i : 0 ≤ n P i := depth_nonneg _ hp.nonneg _
  have qn i : 0 ≤ n Q i := depth_nonneg _ hq.nonneg _
  have neg i (hi : i ∉ m.tiles) : n P i = 0 ∧ n Q i = 0 := by
    have : n (P+Q) i ≤ 0 := not_lt.mp hi
    constructor <;> linarith [pn i, qn i, plus i]
  have both (i : m.Tiles) : (if i ∈ A then m.height i else 0) = n P i.val ∧
      (if i ∈ Aᶜ then m.height i else 0) = n Q i.val := by
    have hs : m.height i = n P i.val + n Q i.val := plus _
    by_cases hi : i ∈ A
    · have e : n Q i.val = 0 :=
        le_antisymm (not_lt.mp (fun k => ne_of_depth_pos (i.val.loc w) hd
          (show 0 < n P i.val from hi) k rfl)) (qn _)
      simp [hi,hs,e]
    · have e : n P i.val = 0 := le_antisymm (not_lt.mp hi) (pn _)
      simp [hi,hs,e]
  exact ⟨m,A,
    matches_aux G m w hp cp (fun i => (both i).1) (fun i hi => (neg i hi).1),
    matches_aux G m w hq cq (fun i => by
      have := (both i).2
      split <;> simpa only [*, ↓reduceIte] using this) (fun i hi => (neg i hi).2)⟩

end Build

end Stencil

/-- Separate charge bounds with sum covered by c. -/
def Funded (w : Place F) (c : ℝ≥0∞) (P Q : Rx) : Prop :=
  ∃ a b, Charges w P Q a b ∧ a + b ≤ c

lemma Funded.mono {w : Place F} {P Q P' Q' c}
    (h : Funded w c P Q) (hl : P' ≤ P) (hr : Q' ≤ Q) : Funded w c P' Q' :=
  let ⟨a,b,hf,hc⟩ := h
  ⟨a,b,hf.mono hl hr,hc⟩

namespace Stencil

variable (m : Stencil F G) (w : Place F) (c : ℝ≥0∞)

def funds : Set (Set m.Tiles) :=
  {a | Funded w c (m.ink a) (m.ink aᶜ)}

lemma funds_of_loc {a : Set m.Tiles}
    (h : ∀ i ∈ a, ∀ j ∉ a, i.val.loc w ≠ j.val.loc w) : a ∈ m.funds w c := by
  refine ⟨0,0,Unmixed.charges ?_,by simp⟩
  cases w with
  | finite =>
    rintro b ⟨x,hx,px⟩ ⟨y,hy,py⟩
    obtain ⟨i,hi,ox⟩ := m.pos_iff.mp px
    obtain ⟨j,hj,oy⟩ := m.pos_iff.mp py
    exact h i hi j hj ((ox.fin hx).trans (oy.fin hy).symm)
  | infinite =>
    rintro g ⟨x,hx,px⟩ ⟨y,hy,py⟩
    obtain ⟨i,hi,ox⟩ := m.pos_iff.mp px
    obtain ⟨j,hj,oy⟩ := m.pos_iff.mp py
    exact h i hi j hj ((ox.arch hx).trans (oy.arch hy).symm)

lemma spans_loc {a : Set m.Tiles}
    (hs : ∀ v, ∃ L : Set (Set m.Tiles), Laminar L ∧
      ∀ i ∈ a, i.val.loc w = v → ∀ j ∉ a, j.val.loc w = v →
        ∃ d ∈ L, d ⊆ {k | k.val.loc w = v} ∧ (i ∈ d ↔ j ∉ d) ∧ d ∈ m.funds w c) :
    Spans (m.funds w c) a :=
  spans_fiberwise (fun i => i.val.loc w)
    (m.funds_of_loc _ _ fun _ _ _ hj => (hj trivial).elim)
    (fun _ => m.funds_of_loc _ _ fun _ hi _ hj e => hj (e.symm.trans hi))
    hs

end Stencil

end Guard
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
