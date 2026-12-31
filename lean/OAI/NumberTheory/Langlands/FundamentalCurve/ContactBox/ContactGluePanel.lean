module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Display

/-!
# Menu panels and their bids
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


open Finset
open scoped Classical

namespace Menu

variable {I : Type} [Fintype I] (m : Menu I)

def zone (s : Set I) := m.rest.filter (· ∈ s)
lemma zone_union (s) : m.zone s ∪ m.zone sᶜ = m.rest := by
  ext j
  by_cases h : j ∈ s <;> simp [zone,h]
lemma zone_disjoint (s) : Disjoint (m.zone s) (m.zone sᶜ) := by
  rw [disjoint_left]
  simp only [zone,mem_filter,Set.mem_compl_iff]
  exact fun _ h k => k.2 h.2

def limit (s) := ∑ j ∈ m.zone s, m.z j * m.w j
def price (s) (b) := ∑ j ∈ m.zone s, m.z j * m.lo b j

lemma limit_pair (s) : m.limit s + m.limit sᶜ = m.margin := by
  unfold limit margin
  rw [← sum_union (m.zone_disjoint s),m.zone_union]

lemma price_pair (s b) : m.price s b + m.price sᶜ b = m.cost b := by
  unfold price cost
  rw [← sum_union (m.zone_disjoint s),m.zone_union]

lemma price_nonneg (s b) : 0 ≤ m.price s b :=
  sum_nonneg (fun _ _ => mul_nonneg (m.prices _).le
    (mul_nonneg (Nat.cast_nonneg _) (m.step_pos _).le))

lemma limit_nonneg (s) : 0 ≤ m.limit s :=
  sum_nonneg (fun _ _ => mul_nonneg (m.prices _).le (m.widths _).le)

lemma price_last (s) : m.price s (fun _ => Fin.last _) = m.limit s := by
  simp only [price, lo_last,limit]

end Menu

namespace Rack

open Stage

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [IsTopologicalGroup K] [CompactSpace K] {I : Type} {U : Tray K I} {w : Shape I}

variable [Fintype I] {R : Rack U w} {m : Menu I}


structure Display (R : Rack U w) (m : Menu I) where
  p : R.Screen m.i (w m.i)
  width : m.w = w.size
  z : m.z m.i = 1

namespace Display

variable (P : Display R m)

def buttons (_P : Display R m) (t : Set U.C) := univ.filter fun d => U.c d ∈ t

def board (_P : Display R m) (s) (b) :=
  (m.zone s).inf fun j => R.axis j (m.hi b j)

lemma board_last (s) : P.board s (fun _ => Fin.last _) = ⊤ := by
  refine top_unique (Finset.le_inf fun j _ => ?_)
  rw [Menu.hi,m.lo_last,P.width]
  apply ge_of_eq
  apply eq_of_le_of_rk_ge le_top
  rw [R.basic.one,R.basic.rk_axis,
    min_eq_right ((le_add_of_nonneg_right (m.step_pos j).le).trans (le_max_left ..)),
    div_self (w.pos _).ne']

lemma built_board (s t b) :
    R.Built ({m.i}ᶜ ∩ s) t (P.board s b) := by
  unfold board
  refine built_inf fun _ h => ?_
  apply built_axis
  exact ⟨m.mem_rest.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩

def panel (s : Set I) (t : Set U.C) : Segment.Leaf m.Bid P.p.S (m.limit s) where
  nonneg := m.limit_nonneg s
  mask := R.shade P.p (P.buttons t)
  flag b := P.p.map (R.circuit.dom (P.buttons t) ⊓ P.board s b)
  pure b := P.p.pure ((R.built_dom _ (fun _ _ => Set.mem_univ _)).inf
    ((P.built_board s _ b).mono Set.inter_subset_left (fun _ h => h)))
  le _ := OrderHomClass.monotone P.p.map inf_le_left
  price := m.price s
  good := m.price_nonneg s
  win := ⟨_,(m.price_last s).le,by rw [P.board_last,inf_top_eq];rfl⟩

def overlay (s t) (l : List U.D) : (P.panel s t).Overlay where
  e := R.spin P.p l
  crop := fun ha => R.spin_crop P.p l ha
  holds _ b := by
    unfold Segment.Leaf.part
    change End.Fix _ (P.p.map (R.circuit.dom (P.buttons t) ⊓ P.board s b) ⊓ _)
    rw [← P.p.bar, ← map_inf]
    apply R.spin_fixed
    exact fun d =>
      ((R.circuit.fix_dom d _).inf
        (R.splits (t := ∅) (by simp) (P.built_board s ∅ b)).fix).inf
        (R.axis_clean _ _ d).fix

lemma hosts {s t} {L N} {T : Segment.Sewn L N P.p.S}
    (h : P.p.Houses T (insert m.i s) t)
    {l} (hl : ∀ d ∈ l, U.deck.i d ∈ insert m.i s ∧ U.deck.j d ∈ insert m.i s ∧ U.c d ∈ t) :
    T.Hosts _ (P.overlay s t l) where
  d := h.built (R.built_dom _ fun _ e => (mem_filter.mp e).2)
  j := h.built (R.built_junk fun _ e => (mem_filter.mp e).2)
  flag b := h.built ((R.built_dom _ fun _ e => (mem_filter.mp e).2).inf
    ((P.built_board s t b).mono (fun _ hj => Or.inr hj.2) (fun _ h => h)))
  lives := R.spin_lives P.p T h l hl

lemma eqOn {s} (t) {a b : m.Bid} (h : Set.EqOn a b s) :
    (P.panel s t).price a = (P.panel s t).price b ∧
      (P.panel s t).flag a = (P.panel s t).flag b := by
  simp only [panel]
  refine ⟨sum_congr rfl fun j hj => ?_,?_⟩
  · rw [Menu.lo,Menu.lo,h (mem_filter.mp hj).2]
  · have e : P.board s a = P.board s b := inf_congr rfl fun j hj => by
      rw [Menu.hi,Menu.hi,Menu.lo,Menu.lo,h (mem_filter.mp hj).2]
    rw [e]

lemma interlaces (s t) : (P.panel s t).Interlaces (P.panel sᶜ tᶜ) := by
  intro a b
  let c := s.piecewise a b
  have h : Set.EqOn c a s := fun _ e => Set.piecewise_eq_of_mem _ _ _ e
  have k : Set.EqOn c b sᶜ := fun _ e => Set.piecewise_eq_of_notMem _ _ _ e
  exact ⟨c,(P.eqOn t h).1,(P.eqOn t h).2,P.eqOn tᶜ k⟩

omit [Fintype I] in
lemma mask (t) :
    R.circuit.dom (P.buttons t) ⊓ R.circuit.dom (P.buttons tᶜ) = R.mask U.deck := by
  have e : P.buttons t ∪ P.buttons tᶜ = univ := by
    ext d
    by_cases h : U.c d ∈ t <;> simp [buttons,h]
  rw [Circuit.dom,Circuit.dom,← inf_union,e]
  rfl

lemma masks (s t) :
    (P.panel s t).mask.d ⊓ (P.panel sᶜ tᶜ).mask.d = P.p.map (R.mask U.deck) := by
  rw [← P.mask t,map_inf]
  rfl

lemma board_pair (s b) :
    P.board s b ⊓ P.board sᶜ b = m.flag R.axis b := by
  rw [board,board, ← inf_union, m.zone_union]
  rfl

omit [Fintype I] in
private lemma distribute {L : Type} [Lattice L] [BoundedOrder L]
    (s : Finset I) (d : L) (f : I → L) (x : L) :
    d ⊓ s.inf f ⊓ x = (s.inf fun i => d ⊓ f i) ⊓ (d ⊓ x) := by
  refine le_antisymm (le_inf (Finset.le_inf fun i hi => inf_le_left.trans
    (inf_le_inf_left _ (Finset.inf_le hi)))
    (inf_le_inf_right _ inf_le_left)) ?_
  exact le_inf (le_inf (inf_le_right.trans inf_le_left) (Finset.le_inf fun i hi =>
    inf_le_left.trans ((Finset.inf_le hi).trans inf_le_right))) (inf_le_right.trans inf_le_right)

lemma level (s t x) :
    (P.panel s t).level (P.panel sᶜ tᶜ) x =
      P.p.map (m.base (fun j a => R.mask U.deck ⊓ R.axis j a) x) := by
  rw [Segment.Leaf.level,Menu.base,map_finset_sup]
  refine sup_congr rfl fun b _ => ?_
  dsimp only [panel, Function.comp_apply]
  rw [m.price_pair,P.z,div_one,← P.p.bar,← map_inf, ← map_inf,
    inf_inf_inf_comm (R.circuit.dom ..),P.mask,P.board_pair,Menu.flag,distribute]
  rfl


section
omit [Fintype I]
include P
lemma H : m.H = w m.i := by rw [Menu.H,P.z,P.width,one_mul]

lemma density (x) :
    gap x (⊥ : R.L) / m.H = (w m.i)⁻¹ * P.p.S.density (P.p.map x) := by
  rw [gap,inf_bot_eq,R.basic.zero,P.p.rank,P.H]
  ring

lemma g (x y) :
    gap x y = (w m.i)⁻¹ * gap (P.p.map x) (P.p.map y) := by
  rw [← P.p.gaps];ring

end

include P

lemma glues {M} (hM : 0 ≤ M)
    {s t} (e : s ∩ t ⊆ {m.i}) {l r} (hl : U.deck.On s l) (hr : U.deck.On t r) :
    R.Glues U.deck m M l r := by
  let u := U.c '' {d | d ∈ l}
  obtain ⟨L,N,T,st,hlft,hrgt⟩ := P.p.split s u
  have lp : T.Hosts _ (P.overlay s u l) :=
    P.hosts hlft (fun d hd =>
      ⟨Or.inr (hl d hd).1,Or.inr (hl d hd).2.1,⟨d,hd,rfl⟩⟩)
  have rp : T.swap.Hosts _ (P.overlay sᶜ uᶜ r) := by
    apply P.hosts hrgt
    have sub : t ⊆ insert m.i sᶜ := by
      intro j hj
      by_cases h : j ∈ s
      · exact Or.inl (e ⟨h,hj⟩)
      · exact Or.inr h
    intro d hd
    obtain ⟨a,b,n⟩ := hr d hd
    refine ⟨sub a,sub b,?_⟩
    rintro ⟨d',hd',eq⟩
    cases U.c.injective eq
    obtain ⟨a',b',_⟩ := hl d hd'
    exact n ((Set.mem_singleton_iff.mp (e ⟨a',a⟩)).trans
      (Set.mem_singleton_iff.mp (e ⟨b',b⟩)).symm)
  have hg := T.hosts_glued st (P.interlaces s u) lp rp hM
  simp only [P.level,m.limit_pair,P.masks,overlay,R.spin_map,← map_sup] at hg
  dsimp only [Glues,Menu.inside]
  rw [P.density,P.H]
  exact hg.scale _ (fun _ _ => P.g ..) (fun _ _ => P.g ..) (fun _ _ => P.g ..)

end Display
end Rack

namespace Stage

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K]
    {I C : Type} [Fintype I] [Fintype C] {X : Stage K I C}

theorem glues {w v} (b : X.Basic w v) {m : Menu I}
    (p : X.Screen m.i (w m.i)) (hw : m.w = w.size) (hz : m.z m.i = 1)
    {D} [Fintype D] {P : Deck K I C D} (hp : P.Fits v) {M} (hM : 0 ≤ M)
    {s t} (e : s ∩ t ⊆ {m.i}) {l r} (hl : P.On s l) (hr : P.On t r) :
    X.Glues P m M l r :=
  let R : Rack { C := C, D := D, v := v, deck := P, well := hp } w := ⟨X,b⟩
  (⟨p,hw,hz⟩ : R.Display m).glues hM e hl hr

end Stage

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
