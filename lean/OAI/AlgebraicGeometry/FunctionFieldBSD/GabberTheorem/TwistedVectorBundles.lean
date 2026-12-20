module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.GabberTheorem.Statement
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GabberTheorem.Near
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GabberTheorem.Kernel

/-!
# Charged bundles by moving the defect locus

Inspired by de Jong, *A result of Gabber*. We start with bundles
near finite sets (`Near`) and use the kernel construction (`Kernel`)
with many simultaneous defects. Finite dimension ensures a finite
induction.

Fix a positive annihilator n, taken sufficiently large. To cover
codimension c too: arrange n+1 bundles whose domains U a pairwise
cover points through codimension c. Make for each a an admissible
W a, through any requested finite subset of the intersection of
all other domains, in particular hitting the codimension c holes of
U a. Make these jointly cover the intersection of all domains.
The kernel constructions glue to give a charged bundle on the union
of W a.
-/

@[expose] public noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Scheme TB Order TopologicalSpace OAI.NumberTheory.Transcendence
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber

variable {X : Scheme.{0}} {c n : ℕ}

-- Codimension < c.
def low (X : Scheme.{0}) (c : ℕ) : Set X := {x | coheight x < c}

lemma low_zero : low X 0 = ∅ := by simp [low]

lemma low_drop {x y : X} (hx : x ∈ low X (c+1)) (le : x < y) : y ∈ low X c :=
  lt_of_not_ge fun ge =>
    not_le_of_gt (show coheight x < c+1 by exact_mod_cast hx)
      ((add_le_add_left ge 1).trans (coheight_add_one_le le))

variable [IsNoetherian X]

-- Same generic-points argument as Geo.Cycle.Chow finite_maximal_points.
lemma finite_holes {U V : X.Opens} (h : low X c ∩ V ⊆ U) :
    ((low X (c+1) ∩ V) \ U).Finite := by
  obtain ⟨T,f,cl,i,eq⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible U.isOpen.isClosed_compl
  let y (t : T) := (i _ t.2).genericPoint
  have gen (t : T) : IsGenericPoint (y t) t.val :=
    (i _ t.2).isGenericPoint_genericPoint (cl _ t.2)
  have : Finite T := f
  refine (Set.finite_range y).subset ?_
  rintro x ⟨⟨hx,xv⟩,out⟩
  obtain ⟨t,m,xt⟩ : x ∈ ⋃₀ T := by rw [← eq]; exact out
  let b : T := ⟨t,m⟩
  have ny : y b ∉ U := by
    change y b ∈ (U : Set X)ᶜ
    rw [eq]
    exact ⟨t,m,(gen b).mem⟩
  have sp := (gen b).specializes xt
  by_cases e : y b ≤ x
  · exact ⟨b,(sp.antisymm (Scheme.le_iff_specializes.mp e)).eq⟩
  · have lt := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr sp) e
    exact (ny (h ⟨low_drop hx lt,sp.mem_open V.isOpen xv⟩)).elim

lemma finite_all {U : X.Opens} (h : low X c ⊆ U) : (low X (c+1) \ U).Finite := by
  simpa using finite_holes (V := ⊤) (U := U) (c := c) (fun _ hx => h hx.1)

lemma choose_pairs (P : X.Opens → Prop)
    (nearP : ∀ S : Set X, S.Finite → ∃ U : X.Opens, low X c ⊆ U ∧ S ⊆ U ∧ P U) (n : ℕ) :
    ∃ U : Fin n → X.Opens, (∀ a, low X c ⊆ U a) ∧ (∀ a, P (U a)) ∧
      ∀ a b, a ≠ b → low X (c+1) ⊆ (U a : Set X) ∪ U b := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun a => a.elim0,fun a => a.elim0,fun a => a.elim0⟩
  | succ n ih =>
    obtain ⟨U,lo,p,pair⟩ := ih
    obtain ⟨W,l,s,t⟩ := nearP _ (Set.finite_iUnion fun a => finite_all (lo a))
    have k (a) : low X (c+1) ⊆ (W : Set X) ∪ U a :=
      fun _ hx => or_iff_not_imp_left.mpr (fun nw => by_contra fun ne =>
        nw (s (Set.mem_iUnion.mpr ⟨a,hx,ne⟩)))
    refine ⟨Fin.cons W U, Fin.cases l lo, Fin.cases t p,?_⟩
    refine Fin.cases (Fin.cases (fun ne => (ne rfl).elim) (fun b _ => k b)) fun a =>
      Fin.cases (fun _ _ hx => Or.symm (k a hx)) fun b ne =>
        pair a b (fun e => ne (congrArg _ e))

lemma choose_cover (V : X.Opens) (P : Fin n → X.Opens → Prop)
    (nearP : ∀ a (S : Set X), S.Finite → S ⊆ V → ∃ W : X.Opens, S ⊆ W ∧ P a W) :
    ∃ W : Fin n → X.Opens, (∀ a, P a (W a)) ∧ low X n ∩ V ⊆ (iSup W : X.Opens) := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun a => a.elim0, by simp [low_zero]⟩
  | succ n ih =>
    obtain ⟨W,p,cov⟩ := ih (fun a => P a.succ) (fun _ => nearP _)
    obtain ⟨A,s,t⟩ := nearP 0 _ (finite_holes cov) fun _ hx => hx.1.2
    refine ⟨Fin.cons A W, Fin.cases t p,fun x hx => Opens.mem_iSup.mpr ?_⟩
    by_cases h : x ∈ iSup W
    · obtain ⟨a,xa⟩ := Opens.mem_iSup.mp h
      exact ⟨a.succ,xa⟩
    · exact ⟨0,s ⟨hx,h⟩⟩

lemma choose_wider {U : Fin (n+1) → X.Opens}
    (lo : ∀ a, low X c ⊆ U a)
    (pair : ∀ a b, a ≠ b → low X (c+1) ⊆ (U a : Set X) ∪ U b)
    (all : low X (n+1) = Set.univ)
    (P : Fin (n+1) → X.Opens → Prop)
    (nearP : ∀ a (S : Set X), S.Finite → S ⊆ others U a →
      ∃ W : X.Opens, S ⊆ W ∧ P a W) :
    ∃ W : Fin (n+1) → X.Opens, (∀ a, P a (W a)) ∧
      iInf U ≤ iSup W ∧ low X (c+1) ⊆ (iSup W : X.Opens) := by
  let D a := low X (c+1) \ U a
  have sub (a) : D a ⊆ others U a := by
    rw [others,Opens.coe_iInf]
    exact fun _ hx => Set.mem_iInter.mpr fun b => (pair _ _ b.2 hx.1).resolve_right hx.2
  obtain ⟨W,p,cov⟩ := choose_cover (iInf U)
    (fun a W => P a W ∧ D a ⊆ W) fun a S sf s =>
      let ⟨W,w,t⟩ := nearP a _ (sf.union (finite_all (lo a)))
        (Set.union_subset (fun _ hx => core_le U a (s hx)) (sub a))
      ⟨W,fun _ hx => w (.inl hx), t, fun _ hx => w (.inr hx)⟩
  rw [all,Set.univ_inter] at cov
  refine ⟨W,fun a => (p a).1,cov,fun x hx => by_contra fun ne => ne (cov ?_)⟩
  rw [Opens.coe_iInf]
  exact Set.mem_iInter.mpr fun a =>
    by_contra fun na => ne (le_iSup W a ((p a).2 ⟨hx,na⟩))

def Stage (g : X.Gerb) (c : ℕ) :=
  ∀ S : Set X, S.Finite → ∃ U : X.Opens, low X c ⊆ U ∧ S ⊆ U ∧ ExistsOn g U

variable {L : X.Line} {g : X.Gerb}

lemma advance (amp : L.IsAmple) (pos : 0 < n) (hg : g^n = 1)
    (all : low X (n+1) = Set.univ)
    (ih : Stage g c) : Stage g (c+1) := by
  intro S sf
  obtain ⟨U,lo,p,pair⟩ := choose_pairs (c := c) (fun V => S ⊆ V ∧ ExistsOn g V)
    (fun _ tf =>
      let ⟨U,u,v,w⟩ := ih _ (sf.union tf)
      ⟨U,u,fun _ hx => v (.inr hx),fun _ hx => v (.inl hx),w⟩) (n+1)
  choose I fin dec ne E h using fun a => (p a).2
  let T := TB.tprod fun b => res (iInf_le U b) (E b)
  obtain ⟨W,t,cov,ok⟩ := choose_wider lo pair all (Admissible g U T)
    fun _ _ => admissible amp hg h
  have su : S ⊆ (iInf U : X.Opens) := by
    rw [Opens.coe_iInf]
    exact Set.subset_iInter fun a => (p a).1
  exact ⟨_,ok, fun _ hx => cov (su hx), glue_admissible pos t cov⟩

omit [AlgebraicGeometry.IsNoetherian X] in
lemma large_kills (dim : krullDim X < ⊤) (tor : ∃ m : ℕ, 0 < m ∧ g^m = 1) :
    ∃ n : ℕ, 1 < n ∧ g^n = 1 ∧ low X (n+1) = Set.univ := by
  obtain ⟨d,b⟩ : ∃ d : ℕ, krullDim X < ↑(d : ℕ∞) := by
    generalize krullDim X = k at *
    induction k with
    | bot => exact ⟨0,WithBot.bot_lt_coe _⟩
    | coe k =>
      obtain ⟨d,h⟩ := ENat.exists_nat_gt (WithBot.coe_lt_coe.mp dim).ne
      exact ⟨d,WithBot.coe_lt_coe.mpr h⟩
  obtain ⟨m,p,t⟩ := tor
  have le := Nat.le_mul_of_pos_left (d+2) p
  refine ⟨m*(d+2), by omega, by rw [pow_mul,t,one_pow],Set.eq_univ_of_forall fun x => ?_⟩
  exact (WithBot.coe_lt_coe.mp ((coheight_le_krullDim x).trans_lt b)).trans
    (Nat.cast_lt.mpr (by omega))

variable [EtIntegralBC.{0}] [EtIntegralBC.{1}]

lemma every (amp : L.IsAmple) (pos : 1 < n) (hg : g^n = 1)
    (all : low X (n+1) = Set.univ) (c : ℕ) :
    Stage g c := by
  induction c with
  | zero =>
    intro S sf
    obtain ⟨U,u,t⟩ := near pos hg amp sf
    exact ⟨U,low_zero.symm ▸ Set.empty_subset _, u,t⟩
  | succ c ih => exact advance amp (by omega) hg all ih

lemma multiple (dim : krullDim X < ⊤) (amp : L.IsAmple)
    (tor : ∃ m : ℕ, 0 < m ∧ g^m = 1) :
    ∃ r : ℕ, 0 < r ∧ ∀ s, r ∣ s → ∃ B : X.TB (Fin s), B.Charge g := by
  obtain ⟨n,pos,t,all⟩ := large_kills dim tor
  obtain ⟨U,u,_,i,_,_,_,A,h⟩ := every amp pos t all (n+1) ∅ Set.finite_empty
  have sub : Set.range (𝟙 X) ⊆ Set.range U.ι := by
    rw [U.range_ι]
    exact fun _ _ => u (all.symm ▸ Set.mem_univ _)
  have p := h.pull (IsOpenImmersion.lift _ _ sub)
  rw [band,← Hom.gerbMap_comp,IsOpenImmersion.lift_fac,gerbMap_id] at p
  refine ⟨Fintype.card i,Fintype.card_pos,?_⟩
  rintro s ⟨k,rfl⟩
  let e : (Fin k × i) ≃ Fin (Fintype.card i * k) :=
    Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  exact ⟨_,(p.copies _).reindex e⟩

instance : Gabber where
  many dim amp ι _ g hg := by
    obtain ⟨L,l⟩ := amp
    choose r pos h using fun i => multiple dim l (hg i)
    let := Fintype.ofFinite ι
    exact ⟨∏ i, r i, Finset.prod_pos (fun _ _ => pos _), fun _ =>
      h _ _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber
