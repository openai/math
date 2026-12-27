module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple.Tow

/-! # Peripheral letters via singleton projections -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple

open Function Common TruncPath Cord
open scoped TensorProduct


open Strait Module Wake
open scoped Common.Analytic

/-- Several punctures and all the solo fillings. -/
structure Coast (h : ℕ) (Y : QP Qbar) (I : Type) where
  main : Strait h Y
  solo : I → Strait h Y
  fill : ∀ s, main.Route (solo s) 1
  bound v : finrank ℚ (main.X.rudder v) ≤ Nat.card I + 1
  one v s : finrank ℚ ((solo s).X.rudder v) ≤ 2
  meridians v : ∃ d : Frame (Y.rudder v), ∀ s : I, ∃ g, ∀ t,
    Corner d ((solo t).view v) (((fill t).atV v).loop g) (s=t)

namespace Coast
variable {h : ℕ} {Y : QP Qbar} {I J : Type}
variable (C : Coast h Y I) {v : meshAlg.V} {d : Frame (Y.rudder v)}

abbrev signal (s) (v) := (C.fill s).atV v

abbrev test (s) (v) := (C.signal s v).gr 2

def frame (v) := (C.meridians v).choose

def Lights (d : Frame (Y.rudder v)) (g : C.main.Loops v) (s : Option I) : Prop :=
  ∀ t, Corner d ((C.solo t).view v) ((C.signal t v).loop g) (s = some t)

/-- A ray which tests as a corner has weight two. -/
lemma ray_two (g) (t : I) {p} (k : Corner d ((C.solo t).view v) ((C.signal t v).loop g) p) :
    C.main.ray g ∈ C.main.F 2 v := by

  classical
  obtain ⟨hp,_⟩ := (C.solo t).corner d _ p k
  have e := (C.solo t).bearing_zero le_rfl hp
  rw [← (C.signal t v).map_ray, (C.signal t v).bearing, one_smul] at e
  rw [F_two]
  exact ⟨Adams.ray_lie _,e⟩

lemma test_ray (g) (t : I) {p} [Decidable p]
    (k : Corner d ((C.solo t).view v) ((C.signal t v).loop g) p) (m) :
    C.test t v (C.main.symbol 2 v ⟨C.main.ray g,m⟩) =
      if p then (C.solo t).crest d else 0 := by
  obtain ⟨_,e⟩ := (C.solo t).corner d _ p k
  unfold test
  rw [Tow.gr_symbol, ← e]
  exact congrArg _ (Subtype.ext ((C.signal t v).map_ray _))

variable [_root_.Finite I]

abbrev Tower := Cord.pi (fun t => (C.solo t).Gr 2)

def lookout (v) : C.main.Gr 2 v →ₗ[ℚ] C.Tower v := LinearMap.pi (fun t => C.test t v)


lemma lookout_onto (v) : Surjective (C.lookout v) := by
  classical
  let := Fintype.ofFinite I
  intro y
  have each (s : I) :
      ∃ z, ∀ t, C.test t v z = if s=t then y t else 0 := by
    obtain ⟨d,p⟩ := C.meridians v
    obtain ⟨g,k⟩ := p s
    obtain ⟨a,w⟩ := ((C.solo s).singleton d (C.one v s)).2 (y s)
    refine ⟨a • C.main.symbol 2 v ⟨_,C.ray_two _ s (k s)⟩,fun t => ?_⟩
    rw [map_smul,C.test_ray g t (k t)]
    by_cases e : s=t
    · subst t
      simpa using w
    rw [_root_.ite_eq_right e, _root_.ite_eq_right e, smul_zero]
  choose z r using each
  refine ⟨∑ s, z s,funext fun t => ?_⟩
  change C.test t v (∑ s, z s) = y t
  simp [map_sum,r]


lemma lookout_bijective (v) : Bijective (C.lookout v) := by
  let := Fintype.ofFinite I
  have r : finrank ℚ (C.Tower v) = Nat.card I := by
    change finrank ℚ (∀ t, (C.solo t).Gr 2 v) = _
    rw [finrank_pi_fintype]
    simp [fun t => ((C.solo t).singleton (C.frame v) (C.one v t)).1, Nat.card_eq_fintype_card]
  have s := C.bound v
  have u := C.main.rank_second (C.frame v)
  have e := C.lookout_onto v
  have b := LinearMap.finrank_le_finrank_of_surjective e
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank ℚ (C.main.Gr 2 v) = finrank ℚ (C.Tower v) by omega)).mpr e,e⟩

lemma beacon {x y} (h : ∀ t, C.test t v x = C.test t v y) : x=y :=
  (C.lookout_bijective v).1 (funext h)

def iso (v) := LinearEquiv.ofBijective _ (C.lookout_bijective v)

lemma over : (C.main.Gr 2).Over C.Tower C.iso :=
  Cord.hom_pi _ (fun t => (C.fill t).hom_gr _)


open Classical

def part (s t : I) (v) : Y.rudder.tensor Y.rudder v →ₗ[ℚ] (C.solo t).Gr 2 v :=
  if s=t then TensorProduct.lift ((C.solo t).omegaForm v) else 0

omit [_root_.Finite I] in
lemma hom_part (s t : I) :
    (Y.rudder.tensor Y.rudder).Hom ((C.solo t).Gr 2) (C.part s t) := by
  unfold part
  by_cases h : s=t
  · simp only [h,↓reduceIte]
    exact (C.solo t).pair_form.lift
  simp only [_root_.ite_eq_right h]
  exact hom_zero ..

def hook (s : I) (v) : Y.rudder.tensor Y.rudder v →ₗ[ℚ] C.main.Gr 2 v :=
  (C.iso v).symm.toLinearMap ∘ₗ LinearMap.pi (fun t => C.part s t v)

lemma hom_hook (s : I) :
    (Y.rudder.tensor Y.rudder).Hom (C.main.Gr 2) (C.hook s) :=
  C.over.symm.comp (hom_pi _ (C.hom_part s))

lemma test_hook (s t : I) (x) : C.test t v (C.hook s v x) = C.part s t v x :=
  congrFun ((C.iso v).apply_symm_apply (fun t => C.part s t v x)) t

variable (d)

def coin (s : I) := C.hook s v (d.x ⊗ₜ d.y)

lemma test_coin (s t : I) :
    C.test t v (C.coin d s) = if s=t then (C.solo t).crest d else 0 := by
  rw [coin,test_hook,part]
  split
  · exact TensorProduct.lift.tmul (f' := (C.solo t).omegaForm v) d.x d.y
  rfl

lemma det_hook (s : I) (x) :
    C.hook s v x = TensorProduct.lift d.det x • C.coin d s := by
  change Y.rudder v ⊗[ℚ] Y.rudder v at x
  induction x with
  | add _ _ i j => rw [map_add,map_add,add_smul,i,j]
  | tmul x y =>
    rw [TensorProduct.lift.tmul]
    refine C.beacon fun t => ?_
    rw [test_hook, map_smul,test_coin,part]
    split
    · exact (TensorProduct.lift.tmul (f' := (C.solo t).omegaForm v) x y).trans
        ((C.solo t).form_eq d x y)
    rw [LinearMap.zero_apply,smul_zero]

lemma coins_span (S : Submodule ℚ (C.main.Gr 2 v))
    (k : ∀ s, C.coin d s ∈ S) (x) : x ∈ S := by
  let := Fintype.ofFinite I
  choose a z using fun s => ((C.solo s).singleton d (C.one v s)).2 (C.test s v x)
  have r : ∑ s, a s • C.coin d s = x := C.beacon (fun t => by simp [map_sum,test_coin,z])
  rw [← r]
  exact S.sum_mem (fun s _ => S.smul_mem _ (k s))


@[instance_reducible]
def profile : Profile h Y.rudder I where
  toWake := C.main.wake
  handle := C.main.handle
  hom_handle := C.main.hom_handle
  onto_handle := C.main.onto_handle
  hook := C.hook
  hom_hook := C.hom_hook
  span v := fun x _ => C.coins_span (C.frame v) _
    (fun s => le_iSup (fun t => LinearMap.range (C.hook t v)) s ⟨_,rfl⟩) x
  null s v x y := by
    rw [C.det_hook (C.frame v) s x,C.det_hook (C.frame v) s y,
      map_smul,map_smul,LinearMap.smul_apply,Wake.join_self,smul_zero,smul_zero]

def token : Option I → C.main.Gr 2 v
  | none => 0
  | some s => C.coin d s

lemma test_token (s) (t : I) :
    C.test t v (C.token d s) = if s = some t then (C.solo t).crest d else 0 := by
  cases s <;> simp [token,test_coin]

lemma token_hooks (s) (x) :
    C.profile.hooks s v x = TensorProduct.lift d.det x • C.token d s := by
  cases s
  · rw [token,smul_zero]; rfl
  · exact C.det_hook d _ _

variable {d}

lemma symbol_lights {g s} (k : C.Lights d g s) (m) :
    C.main.symbol 2 v ⟨C.main.ray g,m⟩ = C.token d s := by
  refine C.beacon fun t => ?_
  rw [C.test_ray _ t (k t),test_token]


section Jump
variable [_root_.Finite J] (D : Coast h Y J) {c : ℚ}

lemma sign_jump (t : C.main.Tow D.main v c) (p : I → Option J)
    (k : ∀ s, ∃ d g, C.Lights d g (some s) ∧ D.Lights d (t.loop g) (p s)) :
    C.profile.Sign D.profile c p t.move := by
  refine ⟨t.brackets,t.gr_handle,?_⟩
  intro s x
  obtain ⟨d,g,u,w⟩ := k s
  have m := C.ray_two _ s (u s)
  have m' := t.map_F m
  rw [t.map_ray] at m'
  have e : t.gr 2 (C.coin d s) = D.token d (p s) := by
    change t.gr 2 (C.token d (some s)) = _
    rw [← C.symbol_lights u m, t.gr_symbol, ← D.symbol_lights w m']
    exact congrArg _ (Subtype.ext (t.map_ray _))
  change t.gr 2 (C.hook s v x) = _
  rw [C.det_hook d,D.token_hooks d,map_smul,e]

end Jump

section Transport
variable (D : Coast h Y I)

def Follow (t : C.main.Tow D.main v 1) : Prop :=
  ∀ s, ∃ u : (C.solo s).Tow (D.solo s) v 1, ∀ g,
    (D.signal s v).loop (t.loop g) = u.loop ((C.signal s v).loop g)

lemma follow_coin {t} (hf : C.Follow D (v := v) t) (d) (s) :
    t.gr 2 (C.coin d s) = D.coin d s := by
  refine D.beacon fun j => ?_
  obtain ⟨u,k⟩ := hf j
  rw [test_coin,test,t.sq_gr _ _ _ k]

  change u.gr 2 (C.test j v _) = _
  rw [test_coin]
  split
  · exact u.gr_form rfl _ _
  exact map_zero _

lemma sign_follow {t} (hf : C.Follow D (v := v) t) :
    C.profile.Sign D.profile 1 some t.move := by
  refine ⟨t.brackets,t.gr_handle,?_⟩
  intro s x
  change t.gr 2 (C.hook s v x) = D.hook s v x
  rw [C.det_hook (C.frame v), D.det_hook (C.frame v), map_smul, C.follow_coin D hf]

lemma raises {t} (hf : C.Follow C (v := v) t)
    {x i} (hx : x ∈ C.main.S v i) : t.pull x - x ∈ C.main.S v (i+1) := by
  refine t.raises (fun z => ?_) hx
  have k := C.coins_span (C.frame v) (LinearMap.ker (t.gr 2 - LinearMap.id))
    (by intro s; rw [LinearMap.mem_ker,LinearMap.sub_apply,C.follow_coin C hf,
         LinearMap.id_apply,sub_self]) z
  rwa [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero] at k

end Transport
end Coast
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple
