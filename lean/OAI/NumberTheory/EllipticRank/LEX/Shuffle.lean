module

public import OAI.NumberTheory.EllipticRank.LEX.Split

/-! Lifting root permutations to split names and to signals. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

/-- Permutations of roots (left action). -/
def Perm (E : Env) := E.Color → Equiv.Perm ℕ

namespace Perm

instance : Group E.Perm := inferInstanceAs (Group (E.Color → Equiv.Perm ℕ))

def of (p : E.Color → Equiv.Perm ℕ) : E.Perm := p

def index (π : E.Perm) : E.Color → Equiv.Perm ℕ := π

variable (π ρ : E.Perm)

abbrev root : Equiv.Perm E.Root where
  toFun r := ⟨r.color, π.index r.color r.index⟩
  invFun r := ⟨r.color, (π.index r.color).symm r.index⟩
  left_inv _ := Root.ext rfl (Equiv.symm_apply_apply ..)
  right_inv _ := Root.ext rfl (Equiv.apply_symm_apply ..)

@[simp] lemma color (r) : (π.root r).color = r.color := rfl
@[simp] lemma root_mk (c n) : π.root ⟨c,n⟩ = ⟨c,π.index c n⟩ := rfl
@[simp] lemma e (r) : (π.root r).e = r.e := rfl
@[simp] lemma ht (r) : (π.root r).ht = r.ht := rfl
@[simp] lemma root_mul (r) : (π * ρ).root r = π.root (ρ.root r) := rfl
@[simp] lemma root_one (r) : (1 : E.Perm).root r = r := rfl
lemma root_inv : π⁻¹.root = π.root.symm := rfl

def name (π : E.Perm) (n : ℕ) (k : E.Kind) (a : E.Name n k) : E.Name n k :=
  (Name.equiv _ _).symm fun x =>
    Name.equiv _ _ a ⟨fun r => x.1 (π.root r), fun i j b => x.2 i j (π.name i j b)⟩
termination_by n
decreasing_by exact Fin.isLt i

lemma name_eval (n k a x) :
    Name.equiv _ _ (π.name n k a) x =
      Name.equiv _ _ a ⟨fun r => x.1 (π.root r), fun i j b => x.2 i j (π.name i j b)⟩ := by
  rw [name, Equiv.apply_symm_apply]

@[simp]
lemma name_one (n k a) : (1 : E.Perm).name n k a = a := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    apply (Name.equiv _ _).injective
    funext x
    rw [name_eval]
    simp only [fun (i : Fin n) j b => ih i i.isLt j b]
    rfl

@[simp]
lemma name_mul (n k a) : (π * ρ).name n k a = π.name n k (ρ.name n k a) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    apply (Name.equiv _ _).injective
    funext x
    rw [name_eval,name_eval,name_eval]
    simp only [fun (i : Fin n) j b => ih i i.isLt j b]
    rfl

abbrev key (a : E.Key) : E.Key :=
  ⟨a.n, a.kind, π.name _ _ a.name⟩

def mapSpot : E.Spot → E.Spot
  | .root r => .root (π.root r)
  | .key a => .key (π.key a)

@[simp] lemma key_mul (a) : (π * ρ).key a = π.key (ρ.key a) := by simp [key]
@[simp] lemma key_one (a) : (1 : E.Perm).key a = a := by simp [key]

lemma mapSpot_mul (p) : (π * ρ).mapSpot p = π.mapSpot (ρ.mapSpot p) := by
  cases p <;> simp [mapSpot]

lemma mapSpot_one (p) : (1 : E.Perm).mapSpot p = p := by
  cases p <;> simp [mapSpot]

def spot : Equiv.Perm E.Spot where
  toFun := π.mapSpot
  invFun := (π⁻¹).mapSpot
  left_inv p := by rw [← mapSpot_mul, inv_mul_cancel, mapSpot_one]
  right_inv p := by rw [← mapSpot_mul, mul_inv_cancel, mapSpot_one]

lemma spot_mul (p) : (π * ρ).spot p = π.spot (ρ.spot p) := mapSpot_mul ..

lemma spot_inv : (π⁻¹).spot = π.spot.symm := Equiv.ext fun _ => rfl

@[simp] lemma spot_root (r) : π.spot (.root r) = .root (π.root r) := rfl
@[simp] lemma spot_key (a) : π.spot (.key a) = .key (π.key a) := rfl

lemma spot_one (p) : (1 : E.Perm).spot p = p := mapSpot_one ..

@[simp] lemma spot_bundle (p) : (π.spot p).bundle = p.bundle := by cases p <;> rfl
lemma spot_sym (p) : (π.spot p).Sym = p.Sym := by cases p <;> rfl

/-- Precompose a signal by `π.act` for its relabeling by π. -/
def act (ω : E.Ω) : E.Ω
  | .root r => (π.root r).sym ω
  | .key a => (π.key a).pad ω

lemma act_at (ω : E.Ω) (p : E.Spot) :
    p.sym (π.act ω) = cast (π.spot_sym p) ((π.spot p).sym ω) := by cases p <;> rfl

@[simp] lemma root_sym (r : E.Root) : r.sym ∘ π.act = (π.root r).sym := rfl

@[simp] lemma pad (a : E.Key) : a.pad ∘ π.act = (π.key a).pad := rfl

@[simp] lemma arg (a : E.Key) : a.arg ∘ π.act = (π.key a).arg := by
  funext ω
  exact (name_eval π a.n a.kind a.name (levels _ ω)).symm

@[simp] lemma res (a : E.Key) : a.res ∘ π.act = (π.key a).res :=
  congrArg (fun (f : E.Ω → E.Arg a.kind) ω => E.residual a.kind (f ω) ((π.key a).pad ω)) (π.arg a)

lemma act_mul : (π * ρ).act = ρ.act ∘ π.act := by
  funext ω p
  cases p with
  | root => rfl
  | key a =>
      change ω (.key ⟨_,_,(π * ρ).name _ _ a.name⟩) = _
      rw [name_mul]
      rfl

@[simp] lemma act_one : (1 : E.Perm).act = id := by
  funext ω p
  cases p with
  | root => rfl
  | key a =>
      change ω (.key ⟨_,_,(1 : E.Perm).name _ _ a.name⟩) = _
      rw [name_one]
      rfl

@[simp] lemma act_inv_act : π.act ∘ (π⁻¹).act = id := by rw [← act_mul, inv_mul_cancel, act_one]
@[simp] lemma inv_act_act : (π⁻¹).act ∘ π.act = id := by rw [← act_mul, mul_inv_cancel, act_one]

lemma act_surjective : Function.Surjective π.act := Function.RightInverse.surjective
  (show Function.RightInverse (π⁻¹).act π.act from congrFun π.act_inv_act)

variable {k : E.Kind} {f : E.Ω → E.Arg k}

lemma first {n name} (h : First f n name) : First (f ∘ π.act) n (π.name n k name) := by
  obtain ⟨⟨x,y,l⟩,eq,j⟩ := h
  obtain ⟨x,rfl⟩ := π.act_surjective x
  obtain ⟨y,rfl⟩ := π.act_surjective y
  refine ⟨⟨x,y,l⟩, ?_, fun m b t => j m ((π⁻¹).name _ _ b) ?_⟩
  · exact (π.arg ⟨_,_,name⟩).symm.trans (congrArg (· ∘ _) eq)
  · refine ((π⁻¹).arg ⟨_,_,b⟩).symm.trans ?_
    rw [t, Function.comp_assoc, act_inv_act, Function.comp_id]

@[simp] lemma split (k : E.Kind) (f : E.Ω → E.Arg k) :
    E.split k f ∘ π.act = E.split k (f ∘ π.act) := by
  by_cases h : ∃ n a, First f n a
  · obtain ⟨n,a,h⟩ := h
    rw [h.split_eq,(π.first h).split_eq]
    rfl
  have h' : ¬∃ n a, First (f ∘ π.act) n a := by
    rintro ⟨n,a,t⟩
    have j := (π⁻¹).first t
    rw [Function.comp_assoc, act_inv_act, Function.comp_id] at j
    exact h ⟨_,_,j⟩
  rw [Env.split, dite_eq_right h, Env.split, dite_eq_right h']
  rfl

lemma act_congr {c : E.Chart} (hc : c.Sound)
    (agree : ∀ r, Spot.root r ∈ c → π.root r = ρ.root r) (p) (hp : p ∈ c) :
    ∀ ω, p.sym (π.act ω) = p.sym (ρ.act ω) := by
  induction p using (measure Spot.level).wf.induction with
  | h p ih =>
    cases p with
    | root r =>
      have he : π.index r.color r.index = ρ.index r.color r.index :=
        congrArg Root.index (agree _ hp)
      intro ω
      change ω (.root ⟨_, π.index _ _⟩) = _
      rw [he]; rfl
    | key a =>
      have ea : a.arg ∘ π.act = a.arg ∘ ρ.act := by
        funext ω
        exact ((hc a hp).2.inter (Uses.arg a))
          (fun _ m => ih _ (Nat.lt_succ_of_le m.2) m.1 ω)
      have en : π.name _ _ a.name = ρ.name _ _ a.name :=
        Name.arg_inj ((π.arg a).symm.trans (ea.trans (ρ.arg a)))
      intro ω
      change ω (.key ⟨_, _, π.name _ _ a.name⟩) = _
      rw [en]; rfl

end Perm

variable {A : Type} {f : E.Ω → A} {s : Set E.Root} {π ρ : E.Perm}
  {P : Flow.Ports} {T : Test P E.Ω}

lemma On.congr (h : On s f) (agree : Set.EqOn π.root ρ.root s) :
    f ∘ π.act = f ∘ ρ.act := by
  obtain ⟨c,hc,w,u⟩ := h
  funext ω
  exact u fun _ m => Perm.act_congr _ _ hc (fun r t => agree (w r t)) _ m ω

lemma On.fixed (h : On s f) (fix : Set.EqOn π.root id s) : f ∘ π.act = f :=
  (h.congr (ρ := 1) fix).trans (by simp)

lemma Based.congr (h : Based s T) (agree : Set.EqOn π.root ρ.root s) :
    T.pull π.act = T.pull ρ.act := by
  unfold Test.pull
  apply Multiset.map_congr rfl
  intro r m
  exact congrArg (fun f => (⟨r.depth,r.band,f⟩ : Read P E.Ω)) ((h _ m).congr agree)

lemma Based.fixed (h : Based s T) (fix : Set.EqOn π.root id s) : T.pull π.act = T :=
  (h.congr (ρ := 1) fix).trans (by simp)

end Env
end OAI.NumberTheory.EllipticRank.LEX
