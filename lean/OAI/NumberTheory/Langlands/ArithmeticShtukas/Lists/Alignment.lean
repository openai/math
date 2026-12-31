module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Switch
public import OAI.NumberTheory.Langlands.LatticeModifications.Arrangement.Blocks
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Arrangement
public import OAI.NumberTheory.Langlands.LatticeModifications.Fold.Stir
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ListsBasic

@[expose] public section
noncomputable section

/-! # Aligning dominant and antidominant blocks

The conditions `Ready` (finite/regular configurations) and `Balanced`
(high-only packet configurations) lead to-possibly-short-strings of
rotation and exchange moves. The resulting order is segregated, with
right turned histogram (= high list) on both parts.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists

open LatticeModifications Tori

variable {n : ℕ} {Emb : Type} (d : Lists n Emb) (J : d.Leg → Bool)
  (θ : Equiv.Perm Emb) (f : Fold d.Leg)

def passive := d.order.filter (fun i => !(J i))

structure Aligned : Prop where
  front : ∃ l, (∀ i ∈ l, J i = true) ∧ f.order = l ++ d.passive J ∧
    (l.map (d.turned θ f.turn)).Perm d.high
  passive_zero : ∀ i, J i = false → f.turn i = 0

structure Aligns : Prop where
  good : d.GoodHist J
  aligned : ∃ g, Fold.Reach J f g ∧ d.Aligned J θ g

variable {d J θ f}

lemma CycHist.aligns (h : d.CycHist J θ f) (hJ : d.GoodHist J)
    (hm : Fold.Reach J f (Fold.meld J f (d.highFold 0))) :
    d.Aligns J θ f := by
  obtain ⟨l,r,w,p⟩ := h
  obtain ⟨z,hz,e,hr,hl,hp⟩ := hm.via_meld w
  refine ⟨hJ,z,hz,⟨r++l,?_,e,?_⟩,?_⟩
  · intro i hi
    exact (List.mem_filter.mp (w.symm ▸ (List.perm_append_comm.mem_iff.mp hi))).2
  · have er : r.map (d.turned θ z.turn) = r.map (d.turned θ f.turn) :=
      List.map_congr_left fun i hi => by simp [turned,hr i hi]
    have el : l.map (d.turned θ z.turn) = l.map (d.turned θ (fun i => f.turn i - 1)) :=
      List.map_congr_left fun i hi => by simp [turned,hl i hi]
    rwa [List.map_append,er,el]
  · simpa using hp

theorem Ready.aligns (h : d.Ready J) (hl : d.LowOk f)
    (hr : Fold.Reach (fun _ => false) f (d.highFold 0)) :
    d.Aligns J θ f :=
  (h.cyclic θ hl).aligns h.good ((Fold.Reach.sort ..).trans (Fold.Reach.project hr))

theorem Balanced.aligns (h : d.Balanced θ f) (hl : d.LowOk f) :
    d.Aligns d.hi θ f := by
  apply CycHist.aligns h d.goodHist_hi
  have e : Fold.meld d.hi f (d.highFold 0) = Fold.meld d.hi f f := by
    apply Fold.ext
    · funext i; cases i <;> simp [Fold.meld,hl.turn]
    · change _ ++ d.order.filter _ = _ ++ f.order.filter _
      rw [order_filter_low,hl.order]
  rw [e]; exact Fold.Reach.sort ..

lemma mem_passive {i} : i ∈ d.passive J ↔ J i = false := by simp [passive]

lemma GoodHist.passive_perm (h : d.GoodHist J) :
    ((d.passive J).map d.letter).Perm d.high := by
  have p : d.order.Perm (d.order.filter J ++ d.passive J) := by
    exact (List.filter_append_perm ..).symm
  have hp := p.symm.map d.letter
  rw [List.map_append,d.order_map_letter] at hp
  change List.Perm _ _ at h
  exact (List.perm_append_left_iff _).mp ((h.symm.append_right _).trans
    (hp.trans (d.low_perm_high.append_right _)))

variable [NeZero n]

def copies (d : Lists n Emb) : Emb → ℕ := fun _ => n*d.L

lemma balanced_steps {l : List (Letter Emb)} (h : l.Perm d.high) :
    Step.Balanced d.copies (l.map (Letter.toStep n)) := by
  constructor
  · intro s hs; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hs; rfl
  · intro _ s hs
    have he : ∃ a, s = Letter.toStep n a := ⟨⟨s.factor,s.down⟩,Step.ext rfl rfl hs⟩
    obtain ⟨a,rfl⟩ := he
    have hi : Function.Injective (Letter.toStep (Emb:=Emb) n) :=
      fun _ _ e => Letter.ext (congrArg Step.factor e) (congrArg Step.down e)
    rw [List.count_map_of_injective _ _ hi,h.count_eq,d.count_high];rfl

variable (w : PanelData)

lemma blocks_of (h : ∀ b, ((f.order.filter (fun i => J i == b)).map (d.turned θ f.turn)).Perm d.high) :
    (d.arrangement w θ f).Blocks J d.copies :=
  fun b => by
    have he := balanced_steps (h b)
    rw [List.map_map] at he
    exact he

omit [NeZero n] in
lemma turned_of_zero {i} (h : f.turn i = 0) :
    d.turned θ f.turn i = d.letter i := by rw [turned,h,zpow_zero];rfl

lemma GoodHist.blocks (h : d.GoodHist J) :
    (d.arrangement w θ (d.highFold 0)).Blocks J d.copies := by
  apply blocks_of
  intro b
  rw [show d.turned θ (d.highFold 0).turn = d.letter from
      funext fun i => turned_of_zero (by simp)]
  cases b
  · simpa [passive,highFold] using h.passive_perm
  · simpa [highFold,GoodHist] using h

theorem Aligned.groups (h : d.Aligned J θ f) (hJ : d.GoodHist J) :
    (d.arrangement w θ f).Grouped J ∧ (d.arrangement w θ f).Blocks J d.copies := by
  obtain ⟨l,hl,e,p⟩ := h.front
  let a := d.arrangement w θ f
  obtain ⟨el,er,hg⟩ := a.grouped_of J e hl (fun _ hi => mem_passive.mp hi)
  refine ⟨hg, blocks_of w ?_⟩
  intro b
  change ((a.part J b).map _).Perm _
  cases b
  · rw [er,List.map_congr_left (g:=d.letter) (fun i hi =>
      turned_of_zero (h.passive_zero i (mem_passive.mp hi)))]
    exact hJ.passive_perm
  · rwa [el]

def eta (d : Lists n Emb) (J : d.Leg → Bool) (i : d.Leg) :=
  ((d.letter i).toStep n).eta (J i)

def mu (d : Lists n Emb) := Step.blockMu n d.copies

omit [NeZero n] in
theorem shift_mu (d : Lists n Emb) (θ : Equiv.Perm Emb) :
    shift θ d.mu = d.mu := Step.shift_blockMu _ _ _ (fun _ => rfl)

variable (J θ f) in
theorem fold_eta : Tori.fold (d.eta J) θ f.turn = (d.arrangement w θ f).eta J := by
  funext i
  exact (Step.eta_map ((d.letter i).toStep n) (θ ^ f.turn i) _).symm

variable (J θ) in
lemma eta_eq :
    d.eta J = (d.arrangement w θ (d.highFold 0)).eta J := by
  rw [← fold_eta,turn_highFold_zero,fold_zero]

theorem GoodHist.sum_eta (h : d.GoodHist J) : ∑ i, d.eta J i = 0 := by
  rw [eta_eq (w := { m := 0, dim := fun _ => 0 }) (θ:=1)]
  exact (h.blocks _).sum_eta

theorem GoodHist.active_sum (h : d.GoodHist J) :
    ∑ i ∈ Finset.univ.filter (fun i => J i = true), d.eta J i = d.mu := by
  rw [eta_eq (w := { m := 0, dim := fun _ => 0 }) (θ:=1)]
  exact (h.blocks _).active_sum

theorem Aligned.fold_sum (h : d.Aligned J θ f) (hJ : d.GoodHist J) :
    ∑ i, Tori.fold (d.eta J) θ f.turn i = 0 := by
  rw [fold_eta (w := { m := 0, dim := fun _ => 0 })]
  exact (h.groups _ hJ).2.sum_eta

theorem Aligned.fold_active_sum (h : d.Aligned J θ f) (hJ : d.GoodHist J) :
    ∑ i ∈ Finset.univ.filter (fun i => J i = true), Tori.fold (d.eta J) θ f.turn i = d.mu := by
  rw [fold_eta (w := { m := 0, dim := fun _ => 0 })]
  exact (h.groups _ hJ).2.active_sum

theorem Aligned.shift_disp (h : d.Aligned J θ f) (hJ : d.GoodHist J) :
    shift θ (disp (d.eta J) θ f.turn) = disp (d.eta J) θ f.turn := by
  rw [Tori.shift_disp,Finset.sum_sub_distrib,h.fold_sum hJ,hJ.sum_eta,sub_zero,add_zero]

/-- For pressure in a high-only configuration already in list order:
if the high turns restore all species then alignment with *low* active
steps is free at the level of blocks (throughout this lemma the high
turns and tags can be arbitrary; we do not require uniform tags on the
blocks). -/
theorem high_groups (k : d.High → ℤ)
    (e : ∀ i, d.turned θ (d.highFold k).turn i = d.letter i) :
    (d.arrangement w θ (d.highFold k)).Grouped d.cold ∧
    (d.arrangement w θ (d.highFold k)).Blocks d.cold d.copies := by
  constructor
  · exact ((d.arrangement w θ (d.highFold k)).grouped_of d.cold
      (l:=List.ofFn Sum.inl) (r:=List.ofFn Sum.inr) rfl (by simp [cold]) (by simp [cold])).2.2
  apply blocks_of
  intro b
  rw [funext e]
  cases b
  · simpa [highFold,passive] using d.ready_cold.good.passive_perm
  · simpa [highFold,GoodHist] using d.ready_cold.good

omit [NeZero n] in
/-- For forcing in a high-only configuration already in list order:
if the high turns restore all species, alignment can be had without
changing turns. Here we use the high active steps; recuts are accounted
for with terminal tags p, so the exchange of active and passive blocks is
legitimate. -/
theorem high_aligned (k : d.High → ℤ)
    (e : ∀ i, d.turned θ (d.highFold k).turn i = d.letter i) :
    ∃ g, Fold.Reach d.hi (d.highFold k) g ∧ d.Aligned d.hi θ g ∧
      g.turn = (d.highFold k).turn := by
  let f := d.highFold k
  let g := Fold.meld d.hi f f
  have et : g.turn = f.turn := by ext; simp [g,Fold.meld]
  refine ⟨g,Fold.Reach.sort _ _,⟨⟨d.order.filter d.hi,fun _ h => (List.mem_filter.mp h).2,rfl,?_⟩,?_⟩,et⟩
  · rw [et,show d.turned θ f.turn = _ from funext e]
    exact d.goodHist_hi
  · rw [et]; rintro (_|_)
    · intro; rfl
    · simp

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists
