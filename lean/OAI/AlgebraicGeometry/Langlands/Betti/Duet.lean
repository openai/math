module

public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Soft

/-! Mayer–Vietoris for forms. -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti

open Function Set Form

variable {X A B C : Type}
  [TopologicalSpace X] [PlotSpace X] [TopologicalSpace A] [PlotSpace A]
  [TopologicalSpace B] [PlotSpace B] [TopologicalSpace C] [PlotSpace C]

/-- A binary open cover. -/
structure Duet (i : A → X) (j : B → X) (p : C → A) (q : C → B) : Prop where
  left : LocalIso i
  right : LocalIso j
  fst : LocalIso p
  snd : LocalIso q
  injL : Injective i
  injR : Injective j
  injF : Injective p
  injS : Injective q
  union : range i ∪ range j = univ
  sq : i ∘ p = j ∘ q
  inter {x y} : i x = j y → ∃ z, p z = x ∧ q z = y

namespace Duet

variable {i : A → X} {j : B → X} {p : C → A} {q : C → B}
variable (s : Duet i j p q)

include s

lemma flip : Duet j i q p :=
  ⟨s.right, s.left, s.snd, s.fst, s.injR, s.injL, s.injS, s.injF, (union_comm ..).trans s.union,
    s.sq.symm, fun e => (s.inter e.symm).imp fun _ h => h.symm⟩

abbrev l := pull s.left.holo
abbrev r := pull s.right.holo
abbrev f := pull s.fst.holo
abbrev g := pull s.snd.holo

lemma square (b) : s.f (s.l b) = s.g (s.r b) := by
  rw [f,l,g,r, ← pull_comp, ← pull_comp]
  exact pull_congr _ _ s.sq b

lemma sep {a b} (h : s.l a = s.l b) (w : s.r a = s.r b) : a = b := by
  refine eq_of_agree fun x => ?_
  rcases show x ∈ range i ∪ range j from s.union.symm ▸ mem_univ x with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact (eq_pull _ s.left).mp h x
  · exact (eq_pull _ s.right).mp w x

private lemma mend {x y} (e : s.f x = s.g y)
    (b : Form X) (hb : b.supp ⊆ range i) :
    ∃ a, s.l a = s.l b * x ∧ s.r a = s.r b * y := by
  obtain ⟨a,ha,l⟩ := extend_weight s.left s.injL b hb x
  have h : s.g (s.r a) = s.g (s.r b * y) := by
    change s.l a = s.l b * x at l
    rw [←square,l,map_mul,square,e,map_mul]
  refine ⟨a,l,eq_of_agree fun z => ?_⟩
  by_cases hz : j z ∈ b.supp
  · obtain ⟨v,hv⟩ := hb hz
    obtain ⟨w,_,rfl⟩ := s.inter hv
    exact (eq_pull _ s.snd).mp h w
  · refine (off_supp fun m => hz (ha (supp_pull _ s.right.holo m))).trans (off_supp ?_).symm
    exact fun m => hz (supp_pull _ s.right.holo (supp_mul_left _ _ m))

private lemma lend (x : Form C) (b : Form X) (hb : b.supp ⊆ range i) :
    ∃ y, s.g y = s.g (s.r b) * x := by
  have k : (s.r b).supp ⊆ range q := by
    intro z hz
    obtain ⟨_,e⟩ := hb (supp_pull _ s.right.holo hz)
    obtain ⟨w,_,rfl⟩ := s.inter e
    exact ⟨w,rfl⟩
  obtain ⟨y,_,e⟩ := extend_weight s.snd s.injS _ k x
  exact ⟨y,e⟩

variable [Nice X]

lemma glue {x y} (e : s.f x = s.g y) : ∃ a, s.l a = x ∧ s.r a = y := by
  obtain ⟨b,c,h,p,q⟩ := two_button s.left.isOpenMap.isOpen_range
    s.right.isOpenMap.isOpen_range s.union
  obtain ⟨a,l,r⟩ := s.mend e b p
  obtain ⟨a',r',l'⟩ := s.flip.mend e.symm c q
  change s.r _ = s.r _ * _ at r'
  change s.l _ = s.l _ * _ at l'
  exact ⟨a+a', by rw [map_add,l,l', ←add_mul, ←map_add,h,map_one,one_mul],
    by rw [map_add,r,r', ←add_mul, ←map_add,h,map_one,one_mul]⟩

lemma split (z : Form C) : ∃ x y, s.f x - s.g y = z := by
  obtain ⟨b,c,h,p,q⟩ := two_button s.left.isOpenMap.isOpen_range
    s.right.isOpenMap.isOpen_range s.union
  obtain ⟨y,r⟩ := s.lend z b p
  obtain ⟨x,l⟩ := s.flip.lend z c q
  change s.f _ = s.f (s.l _) * _ at l
  refine ⟨x,-y,?_⟩
  rw [map_neg,l,r,square,sub_neg_eq_add,add_comm, ←add_mul, ←map_add, ←map_add,h,
    map_one,map_one,one_mul]

end Duet
end OAI.AlgebraicGeometry.Langlands.Betti
