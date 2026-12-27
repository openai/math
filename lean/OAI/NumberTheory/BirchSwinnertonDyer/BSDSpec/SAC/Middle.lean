module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Volume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Labels
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.ComparatorSACRiemannRoch
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.ComparatorSACMatching
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Exterior.Factor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Agrees.Formulas

/-! Assembly of matching formulas. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type 1} [SmallCategory C] [Abelian C] [MonoidalCategory C]
  [SharedCat.TensorExact C] [SharedCat.Length C]

open P2.Synthetic


variable {W : P2.Wire C} (S : Systems W) {n : ℕ}

open Finset

def defect (D : Internal n) := euler (S n).R D - matching D univ

lemma defect_sub (D : Internal n) (i : Fin n)
    (ha : (D.graph.induce ↑(univ.erase i)).IsAcyclic) (q : SharedCat.Cut P2.Pole) :
    defect S D = defect S (D - P2.Twist.unary i q.val) := by
  simp only [defect, (S n).stat_one.euler_eq]
  rw [sub_eq_sub_iff_sub_eq_sub]
  have h := (S n).stat_one.agrees
  rw [show P2.Twist.unary i q.val = (P2.unaryCut i q : SharedCat.Cut (Internal n)).val from rfl,
    ← h.isLES.euler_cons, (h.root (mem_univ i) q).rr_acyclic ha, matching_change (mem_univ i)]
  · rw [matching_det ha]
    simp
  · simp
  · intro k hk
    simp [hk]


lemma defect_mono (D E : Internal n)
    (ha : ∀ i : Fin n, (E.graph.induce ↑(univ.erase i)).IsAcyclic)
    {s : Finset (Fin n)} (h : ∀ i ∉ s, D.pole i = E.pole i) (le : E.pole ≤ D.pole)
    (same : D.seam = E.seam) : defect S D = defect S E := by
  induction s using Finset.induction_on generalizing D with
  | empty =>
    rw [P2.Twist.ext (funext (fun i => h i (by simp))) same]
  | @insert i s _ ih =>
    let q : SharedCat.Cut P2.Pole := ⟨_,sub_nonneg.mpr (le i)⟩
    have g : D.graph = E.graph := by ext; simp [same]
    rw [defect_sub S D i (g.symm ▸ ha i) q]
    apply ih
    · intro j hj
      rcases eq_or_ne j i with rfl|ne
      · simp [q]
      · simpa [ne] using h j (by simp [ne,hj])
    · intro j
      rcases eq_or_ne j i with rfl|ne
      · simp [q]
      · simpa [ne] using le j
    · simp [same]

lemma defect_eq (D E : Internal n)
    (ha : ∀ i : Fin n, (D.graph.induce ↑(univ.erase i)).IsAcyclic)
    (same : D.seam = E.seam) : defect S D = defect S E := by
  let Z : Internal n := ⟨D.pole ⊓ E.pole,D.seam⟩
  exact (defect_mono S D Z ha (s := univ) (by simp) inf_le_left rfl).trans
    (defect_mono S E Z ha (s := univ) (by simp) inf_le_right same.symm).symm

open P2.Exterior

variable {I : Type} {e : I → Edge n}

structure Pairs (e : I → Edge n) : Prop where
  cover (i) : ∃! b, Incident (e b) i

noncomputable def place (a : Edge n) (k : Fin 2) := if k = 0 then a.l else a.r

lemma place_incident (a : Edge n) (k) : Incident a (place a k) := by
  unfold place; split; exact a.left; exact a.right

lemma place_injective (a : Edge n) : Function.Injective (place a) := by
  intro k l; fin_cases k <;> fin_cases l <;> simp [place,a.lt.ne,a.lt.ne']

namespace Pairs

variable (p : Pairs e)

include p

def equiv : (Σ _ : I, Fin 2) ≃ Fin n := Equiv.ofBijective
  (fun z => place (e z.1) z.2) (by
    constructor
    · rintro ⟨b,k⟩ ⟨b',k'⟩ (h : place (e b) k = place (e b') k')
      obtain rfl := (p.cover (place (e b') k')).unique (h ▸ place_incident (e b) k)
        (place_incident (e b') k')
      rw [place_injective _ h]
    · intro i
      obtain ⟨b,h⟩ := (p.cover i).exists
      rcases h with rfl | rfl
      · exact ⟨⟨b,0⟩,rfl⟩
      · exact ⟨⟨b,1⟩,rfl⟩)

lemma block_eq {b i} (h : Incident (e b) i) : block p.equiv i = b := by
  rcases h with rfl | rfl
  · exact block_leg p.equiv b 0
  · exact block_leg p.equiv b 1

lemma card [Fintype I] : Nat.card I * 2 = n := by
  simpa [Fintype.card_sigma,Nat.card_eq_fintype_card] using Fintype.card_congr p.equiv

/-- Pairs of actual edges give a perfect matching. -/
lemma pm {G : SimpleGraph (Fin n)} (a : ∀ b, Adj G (e b)) :
    ∃ q : PM G, ∀ i, block p.equiv (q.mate i) = block p.equiv i ∧
      edge i (q.mate i) (q.adj i).ne = e (block p.equiv i) := by
  have inc i : Incident (e (block p.equiv i)) i := by
    obtain ⟨b,h⟩ := (p.cover i).exists
    rwa [p.block_eq h]
  let m i := (e (block p.equiv i)).other i
  have eq i : edge i (m i) (inc i).ne = e (block p.equiv i) :=
    (inc i).edge_eq ((e _).incident_other i) _
  have b i : block p.equiv (m i) = block p.equiv i :=
    p.block_eq ((e _).incident_other i)
  refine ⟨⟨m,fun i => ?_,fun i => ?_⟩,fun i => ⟨b i,eq i⟩⟩
  · change (e _).other (m i) = _
    rw [b]
    suffices ∀ (f : Edge n) i, Incident f i → f.other (f.other i) = i from this _ _ (inc i)
    rintro f i (rfl|rfl)
    · change f.other (f.other f.l) = f.l
      simp [Edge.other,f.lt.ne']
    · change f.other (f.other f.r) = f.r
      simp [Edge.other,f.lt.ne']
  · rw [← adj_edge (inc i).ne,eq]
    exact a _

end Pairs

def edges {G : SimpleGraph (Fin n)} (q : PM G) : Finset (Edge n) :=
  univ.image (fun i => edge i (q.mate i) (q.adj i).ne)

lemma perfect {D : Divisor n} (q : PM (twist D).graph) :
    PerfectMatching weights D (edges q) := by
  let f i := edge i (q.mate i) (q.adj i).ne
  have key (e) (h : e ∈ edges q) (i) (a : Incident e i) : e = f i := by
    obtain ⟨j,-,rfl⟩ := mem_image.mp h
    rcases (incident_edge ..).mp a with rfl|rfl
    · rfl
    · exact (((incident_edge ..).mpr (.inr rfl)).edge_eq
        (show Incident (f j) (q.mate (q.mate j)) by
          rw [q.twice j]; exact edge_incident _) _).symm
  refine ⟨⟨fun e he => ?_,fun e a g b i x y =>
    (key _ a i x).trans (key _ b i y).symm⟩,eq_empty_of_forall_notMem fun i h =>
    uncovered_iff.mp h _ (mem_image_of_mem f (mem_univ i)) (edge_incident _)⟩
  rw [← twist_graph]
  obtain ⟨i,-,rfl⟩ := mem_image.mp he
  exact (adj_edge _).mpr (q.adj i)

lemma pairs_pm {D : Divisor n} {m}
    (h : PerfectMatching weights D m) :
    ∃ (p : Pairs (fun b : ↥m => b.val)) (q : PM (twist D).graph),
      edges q = m ∧ ∀ i, block p.equiv (q.mate i) = block p.equiv i := by
  have p : Pairs (fun b : ↥m => b.val) := by
    constructor
    intro i
    have k : i ∉ uncovered m := by simp [h.2]
    rw [uncovered_iff] at k
    push Not at k
    obtain ⟨e,he,a⟩ := k
    exact ⟨⟨e,he⟩,a,fun b hb => Subtype.ext (h.1.2 _ b.prop _ he i hb a)⟩
  obtain ⟨q,k⟩ := p.pm (G := (twist D).graph) (by rw [twist_graph]; exact fun b => h.1.1 _ b.prop)
  refine ⟨p,q,?_,fun i => (k i).1⟩
  ext f
  constructor
  · intro hf
    obtain ⟨i,-,rfl⟩ := mem_image.mp hf
    rw [(k _).2]
    exact (block p.equiv i).prop
  · intro hf
    refine mem_image.mpr ⟨f.l,mem_univ _,((k _).2).trans ?_⟩
    exact congrArg Subtype.val (p.block_eq (b := ⟨f,hf⟩) f.left)

variable [SharedCat.Length.Multiplicative C] [SharedCat.Length.Complete C] (ready : Ready W 1)
  {D : Divisor n} {s : Finset (Fin n)}

lemma edge_length (d : Seam) (A B : Pole) (h : Critical weights d A B) :
    BSD.SharedCat.len ((cohomology S).H (pair A B d) 1) = weights.energy d := by
  have z : (twist (pair A B d)).width (orient false) = 0 := (twist_pair_w0 ..).trans h.1
  have t := ((S 2).stat_one.pair_mixed orient
    (D := twist (pair A B d)) (by rw [z,zero_mul])).len
  rw [z,zero_mul,sub_zero,one_mul,orient_fst,orient_snd,twist_pair_seam] at t
  exact (len_cohomology S _ 1).trans t

def reprIso (D : Divisor n) (k : ℤ) :
    (cohomology S).H D k ≅
      ((Mixed.ofSystem ready (S n)).stat.H k).obj (twist D) :=
  Ind.yoneda.preimageIso (((cohomology S).iso D k).some ≪≫
    ((Mixed.ofSystem ready (S n)).stat.atIso _ _).symm)

lemma restore (p : Pairs e) (h : Cold s (twist D))
    (b) (half : Half (active s (leg p.equiv b)))
    (A B) (c : Critical weights (D.2 (e b)) A B) :
    ∃ x : Internal 2, x.seam = (twist D).seam.restrict (leg p.equiv b) ∧
      (∀ i, x.width i = (twist D).width (leg p.equiv b i)) ∧
      Nonempty ((((Mixed.ofSystem ready (S 2)).stat.H 1).obj x) ≅
        (cohomology S).H (pair A B (D.2 (e b))) 1) := by
  let d := twist (pair A B (D.2 (e b)))
  let f := leg p.equiv b
  let w i := (twist D).width (f i)
  have zero (i) : d.width i = 0 := by
    fin_cases i
    · exact (twist_pair_w0 ..).trans c.1
    · exact (twist_pair_w1 ..).trans c.2
  have seam : d.seam = (twist D).seam.restrict f := by
    have t := (twist_pair_seam A B _).trans (twist_seam D (e b)).symm
    apply P2.SeamTuple.ext
    funext i j
    rw [P2.SeamTuple.restrict_apply]
    fin_cases i <;> fin_cases j
    · simp
    · exact t
    · rw [← P2.SeamTuple.symm, ← (twist D).seam.symm]
      exact congrArg _ t
    · simp
  by_cases z : ∀ i, w i = 0
  · exact ⟨d,seam,fun i => (zero i).trans (z i).symm,
      ⟨(reprIso S ready _ _).symm⟩⟩
  have cd : Cold (active s f) d := cold half (fun i _ => zero i) (by
    rw [seam]
    exact fun i hi j hj => h.null _ ((mem_active ..).mp hi) _ ((mem_active ..).mp hj))
  let x := d + P2.Twist.rectangle (fun i => w i • P2.Pole.H)
  have eq : x.seam = d.seam := by simp [x]
  have iso := same (e := x) (Mixed.ofSystem ready (S 2)).stat cd (fun i hi => by
    have zw : w i = 0 := h.width _ ((mem_active ..).mp hi)
    simp [x,zw]) (by rw [eq]; intros; rfl) 1
  exact ⟨x,eq.trans seam,fun i => by change _ = w i; simp [x,zero],
    ⟨iso.some.symm ≪≫ (reprIso S ready _ _).symm⟩⟩

variable [SymmetricCategory C] [Fintype I]

include ready in
lemma product (p : Pairs e) (h : Cold s (twist D))
    (cases_ :
      (Nonempty (PM (twist D).graph) ∧ Keeps p.equiv (twist D).graph) ∨
      (((S n).R.obj (twist D)).Acyclic ∧ ∃ b, ¬ Adj (twist D).graph (e b))) :
    ProductFormula weights (cohomology S) D e := by
  have card : s.card = Nat.card I := by
    have hh : n = 2 * s.card := by simpa [Half] using h.half
    have := p.card
    omega
  have iso (A B : I → Pole) (c : ∀ b, Critical weights (D.2 (e b)) (A b) (B b)) :
      Nonempty ((cohomology S).H D (Nat.card I) ≅
        tensorPi (fun b => (cohomology S).H (pair (A b) (B b) (D.2 (e b))) 1)) := by
    rw [tensorPi_eq,← card]
    rcases cases_ with ⟨ex,k⟩|⟨z,b,ne⟩
    · choose x seam width iso using fun b => restore S ready p h b
        (h.half.blocks p.equiv h.independent ex.some (k _) b) _ _ (c b)
      have t := factor p.equiv x ready (Mixed.ofSystem ready (S n))
        (fun _ => Mixed.ofSystem ready (S 2)) h ex k seam width
      simp only [Fintype.card_fin] at t
      exact ⟨reprIso S ready _ _ ≪≫ t.some ≪≫
        SharedCat.tensorPi.mapIso (fun b => (iso b).some)⟩
    · refine ⟨(zero_cohomology S ((z _).isZero_homology)).iso
        (IsZero.of_iso ?_ (SharedCat.tensorPi.extract b _))⟩
      refine (tensorRight _).map_isZero (SharedCat.len_eq_zero.mp ?_)
      rw [edge_length S _ _ _ (c b)]
      rw [twist_graph] at ne
      by_contra pos
      exact ne (.inl (by rw [upperEnergy,_root_.dite_eq_left (e b).lt]; exact pos))
  refine ⟨⟨?_,?_⟩,iso⟩
  · let A b := (-weights.μ (D.2 (e b))) • H
    let B b := (-weights.ν (D.2 (e b))) • H
    have c (b) : Critical weights (D.2 (e b)) (A b) (B b) := by
      simp [Critical,A,B,weights.width_H]
    obtain ⟨i⟩ := iso A B c
    refine (SharedCat.len_iso i).trans ?_
    rw [tensorPi_eq, SharedCat.len_tensorPi, finprod_eq_prod_of_fintype]
    exact prod_congr rfl fun b _ => edge_length S _ _ _ (c b)
  · intro j ne
    rw [← card] at ne
    exact zero_cohomology S (middle (S n).stat h ne)

include ready in
lemma forest_zero (D : Divisor n) (h : (graph weights D).IsAcyclic)
    (z : ∀ i, width weights D i = 0) :
    (¬ (∃ m, PerfectMatching weights D m) → ∀ j, IsZero ((cohomology S).H D j)) ∧
    ∀ m, PerfectMatching weights D m →
      m.card * 2 = n ∧ (∀ m', PerfectMatching weights D m' → m' = m) ∧
      ProductFormula weights (cohomology S) D (fun b : ↥m => b.val) := by
  rw [← twist_graph] at h
  obtain ⟨s,size,cross⟩ := side h
  have nn : (twist D).seam.NullOn s :=
    independent_iff.mp (fun i hi j hj g => ((cross i j g).mp hi) hj)
  have ch (h : Half s) : Cold s (twist D) :=
    cold h (fun i _ => (twist_width ..).trans (z i)) nn
  constructor
  · intro p j
    apply zero_cohomology S
    suffices t : ((S n).R.obj (twist D)).Acyclic from (t j).isZero_homology
    rcases size.eq_or_lt with eq|lt
    · exact acyclic (S n).stat (ch eq) (fun ⟨q⟩ => p ⟨_,perfect q⟩)
    · exact critical (S n).stat (fun i _ => (twist_width ..).trans (z i)) nn Subset.rfl Subset.rfl
        (by rw [card_compl]; omega) (fun _ _ _ hj _ => hj)
  · intro m hm
    obtain ⟨p,q,e,k⟩ := pairs_pm hm
    have half : Half s := half_of_injection q.twice.injective
      (fun i => cross _ _ (q.adj i).symm)
    refine ⟨by simpa using p.card,?_,
      product S ready p (ch half) (.inl ⟨⟨q⟩,fun q' => by rw [PM.unique h q' q]; exact k⟩)⟩
    intro m' hm'
    obtain ⟨_,q',e',-⟩ := pairs_pm hm'
    rw [← e',PM.unique h q' q,e]

include ready in
public theorem matchingFormulas :
    MatchingFormulas weights (cohomology S) where
  forest D h := by
    have h' := h
    rw [← twist_graph] at h'
    rw [← matching_univ,forest S D h, matching_det (h'.induce _),
      P2.Twist.rrDet_univ,twist_matrix]
  defect D E same h := by
    rw [← twist_graph] at h
    simp_rw [chi_eq, ← matching_univ]
    refine defect_eq S _ _ (fun i => by
      rw [show ↑(univ.erase i) = {j | j ≠ i} by ext; simp]; exact h i) ?_
    simp [twist,same]
  at_zero := forest_zero S ready
  triangular {n k} D u v pairs zero shape := by
    have ne (i j) : u i ≠ v j :=
      (show Sum.elim u v (.inl i) ≠ Sum.elim u v (.inr j) from pairs.1.ne (by simp))
    have ui : Function.Injective u := fun i j h => Sum.inl.inj (pairs.1
      (show Sum.elim u v (.inl i) = Sum.elim u v (.inl j) from h))
    have vi : Function.Injective v := fun i j h => Sum.inr.inj (pairs.1
      (show Sum.elim u v (.inr i) = Sum.elim u v (.inr j) from h))
    let e i := edge (u i) (v i) (ne i i)
    have inc (i a) : Incident (e i) a ↔ a = u i ∨ a = v i := incident_edge ..
    have pm : Pairs e := by
      constructor
      intro a
      simp_rw [inc]
      obtain ⟨i|i,rfl⟩ := pairs.2 a
      · exact ⟨i,.inl rfl,fun j h => (ui (h.resolve_right (ne i j))).symm⟩
      · exact ⟨i,.inr rfl,fun j h => (vi (h.resolve_left (ne j i).symm)).symm⟩
    rw [← twist_graph] at shape
    let s := univ.image u
    have left (i) : u i ∈ s := mem_image_of_mem _ (mem_univ _)
    have right (i) : v i ∉ s := by
      intro h
      obtain ⟨j,_,e⟩ := mem_image.mp h
      exact ne j i e
    have h : Cold s (twist D) := by
      apply cold
      · unfold s
        rw [Half,card_image_of_injective _ ui]
        simpa [mul_comm] using pm.card.symm
      · intro a ha
        obtain ⟨i,-,rfl⟩ := mem_image.mp ha
        exact (twist_width ..).trans (zero i)
      · refine independent_iff.mp ?_
        intro a ha b hb g
        obtain ⟨i,-,rfl⟩ := mem_image.mp ha
        obtain ⟨j,-,rfl⟩ := shape i b g
        exact right j hb
    refine product S ready pm h ?_
    by_cases diag : ∀ i, Adj (twist D).graph (e i)
    · obtain ⟨p,-⟩ := pm.pm diag
      refine .inl ⟨⟨p⟩,?_⟩
      intro q
      -- Peel in descending order.
      have mate i : q.mate (u i) = v i := by
        induction i using WellFounded.induction
            ((wellFounded_gt : WellFounded ((· > ·) : Fin k → Fin k → Prop))) with
        | h i ih =>
        obtain ⟨j,le,eq⟩ := shape _ _ (q.adj (u i))
        obtain rfl|lt := le.eq_or_lt
        · exact eq
        · exact (lt.ne (ui (q.twice.injective (eq.trans (ih j lt).symm)))).elim
      have l i : block pm.equiv (u i) = i := pm.block_eq ((inc i _).mpr (.inl rfl))
      have r i : block pm.equiv (v i) = i := pm.block_eq ((inc i _).mpr (.inr rfl))
      intro a
      obtain ⟨i|i,rfl⟩ := pairs.2 a
      · rw [Sum.elim_inl,mate,l,r]
      · rw [Sum.elim_inr,r,← mate,q.twice,l]
    · push Not at diag
      obtain ⟨i,bad⟩ := diag
      let g := univ.filter (i ≤ ·)
      refine .inr ⟨critical (S n).stat h.width h.null (u := g.image u)
        (v := (g.erase i).image v) (image_subset_image (subset_univ _)) ?_ ?_ ?_,i,bad⟩
      · intro a ha
        obtain ⟨j,-,rfl⟩ := mem_image.mp ha
        exact mem_compl.mpr (right j)
      · rw [card_image_of_injective _ vi,card_image_of_injective _ ui]
        exact card_erase_lt_of_mem (by simp [g])
      · intro a ha b _ edge
        obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
        obtain ⟨l,le,rfl⟩ := shape j b edge
        have ij := (mem_filter.mp hj).2
        refine mem_image_of_mem _ (mem_erase.mpr ⟨?_,mem_filter.mpr
          ⟨mem_univ _,ij.trans le⟩⟩)
        rintro rfl
        obtain rfl := le.antisymm ij
        exact bad ((adj_edge _).mpr edge)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
