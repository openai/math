module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet.Page

/-!
# Global sections of the explicit resolution
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet

open CategoryTheory Filter Common Simplex
open BSDSpec.Kato (Γ Shelf)
open Nat (Primes)

variable {p q : Primes} {R : Type} [CommRing R] {M N : CRep R Γ} {n : ℕ}

def standard (p : Primes) : M.Cochain n →+ Pad M n (root p) where
  toFun z := ⟨fun _ => homg z, fun _ _ => (spin_homg ..).symm⟩
  map_zero' := atPad_ext fun _ => map_zero homg
  map_add' _ _ := atPad_ext fun _ => map_add homg _ _

lemma at_standard (x : P (root p)) (z : M.Cochain n) :
    atPad x (standard p z) = homg z := rfl

lemma standard_inj : Function.Injective (standard (M := M) (n := n) p) :=
  fun _ _ h => homg_inj (congrArg (atPad default) h)

lemma standard_onto : Function.Surjective (standard (M := M) (n := n) p) := by
  intro t
  obtain ⟨z,hz⟩ := exists_homg (atPad default t) (fun g => by
    rw [← atPad_act, Subsingleton.elim (g • (default : P _)) default])
  exact ⟨z, atPad_ext fun x => by rw [Subsingleton.elim x default, at_standard,hz]⟩

lemma up_standard (z : M.Cochain n) : up (standard p z) = standard p (M.d n z) :=
  atPad_ext fun _ => step_homg z

def Slip : Visits p M →+ Pad M 1 (root p) :=
  -(standard p).comp (Visits p M).subtype.toAddMonoidHom

lemma slip (z : Visits p M) : Slip z = - standard p z.val := rfl

lemma slip_carry (f : M ⟶ N) (z : Visits p M) :
    carry f (Slip z) = Slip (Visits.send f z) := by
  rw [slip, slip, map_neg]
  exact congrArg Neg.neg (atPad_ext fun _ => (homg_map f z.val).symm)

lemma slip_up (z : Visits p M) : (∃ t, up t = Slip z) ↔ ∃ c, M.d 0 c = z := by
  simp only [slip]
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨c,hc⟩ := standard_onto (-t)
    refine ⟨c,standard_inj (p := p) ?_⟩
    rw [← up_standard,hc,map_neg,h,neg_neg]
  · rintro ⟨c,h⟩
    exact ⟨-standard p c, by rw [map_neg,up_standard,h]⟩

section
variable [DiscreteTopology M]

lemma post_standard (z : M.Cochain 1) :
    post (standard p z) = 0 ↔ z ∈ Visits p M := by
  constructor
  · intro e
    have dz : M.d 1 z = 0 := homg_inj (by
      rw [map_zero, ← step_homg]
      exact congrArg (ink default) e)
    exact ⟨dz, fun _ h => (visits_test dz).mp
      (congrArg (margin _ h default (b_root h _)) e)⟩
  · rintro ⟨dz,hz⟩
    exact sheet_ext (fun _ => by rw [map_zero, ink_post, at_standard, step_homg, dz, map_zero])
      (fun q h _ _ => (visits_test dz).mpr (hz q h))

lemma post_slip (z : Visits p M) : post (Slip z) = 0 := by
  rw [slip,map_neg,(post_standard _).mpr z.property,neg_zero]

lemma exists_slip (t : Pad M 1 (root p)) (h : post t = 0) : ∃ z, Slip z = t := by
  obtain ⟨z,hz⟩ := standard_onto (-t)
  have hp : post (standard p z) = 0 := by rw [hz,map_neg,h,neg_zero]
  exact ⟨⟨z,(post_standard _).mp hp⟩, by rw [slip,hz,neg_neg]⟩

end

section
structure Written (z : Couple M) (t : Sheet M (root p)) : Prop where
  face : ink default t = homg z.1
  note (q h) : Link z.1 (z.2 q) (margin q h default (b_root h _) t)

variable {t u : Sheet M (root p)} {z w : Couple M}

lemma root_ext
    (hi : ink default t = ink default u)
    (hm : ∀ q h, margin q h default (b_root h _) t = margin q h default (b_root h _) u) :
    t = u := by
  refine sheet_ext (fun x => ?_) (fun q h x hx => ?_)
  · rwa [Subsingleton.elim x default]
  · obtain rfl := Subsingleton.elim x default
    exact hm _ _

lemma Written.unique (h : Written z t) (h' : Written z u) : t = u :=
  root_ext (h.face.trans h'.face.symm) (fun _ _ => (h.note ..).unique (h'.note ..))

lemma Written.sub (h : Written z t) (h' : Written w u) : Written (z-w) (t-u) where
  face := by rw [map_sub,h.face,h'.face,Prod.fst_sub,map_sub]
  note _ _ := by rw [map_sub]; exact (h.note ..).sub (h'.note ..)

lemma written (z : Pairs p M) : ∃ t : Sheet M (root p), Written z.val t := by
  obtain ⟨dz,hz,cz⟩ := z.property
  choose l hl using fun q h => link_exists dz (hz q h)
  refine ⟨mkSheet (fun _ => homg z.val.1) (fun q h _ _ => l q h) ?_, rfl, hl⟩
  exact {
    cycle := fun _ => by rw [step_homg,dz,map_zero]
    act := fun _ _ => (spin_homg ..).symm
    tracks := fun _ _ _ _ => (hl ..).tracks
    turn := fun _ _ _ _ _ _ => ((hl ..).turn ..).symm
    clean := cz.mono fun _ c _ _ _ => (hl ..).clean c
  }

def printSheet : Pairs p M →+ Sheet M (root p) :=
  .ofMapSub (fun z => (written z).choose)
    (fun z w => (written (z-w)).choose_spec.unique
      ((written z).choose_spec.sub (written w).choose_spec))

lemma print_spec (z : Pairs p M) : Written z.val (printSheet z) :=
  (written z).choose_spec

lemma print_copy (f : M ⟶ N) (z : Pairs p M) :
    copySheet f (printSheet z) = printSheet (Pairs.send f z) := by
  symm; apply (print_spec _).unique
  constructor
  · rw [ink_copy,(print_spec z).face]
    exact (homg_map f z.val.1).symm
  · intro q h
    rw [margin_copy]
    exact ((print_spec z).note q h).map f

variable [DiscreteTopology M]

lemma Written.post_iff (h : Written z t) : (∃ a, post a = t) ↔ PairsNull p M z := by
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨k,rfl⟩ := standard_onto a
    have dk : M.d 1 k = z.1 := by
      apply homg_inj
      rw [← step_homg, ← h.face, ink_post,at_standard]
    exact ⟨k,dk,fun q hq => ((h.note q hq).test k dk).mp rfl⟩
  · rintro ⟨k,dk,hk⟩
    refine ⟨standard p k,root_ext ?_ (fun q hq => ((h.note q hq).test k dk).mpr (hk q hq))⟩
    rw [ink_post,at_standard,step_homg,dk,h.face]

variable [Finite M]

lemma Written.mem (h : Written z t) : z ∈ Pairs p M := by
  refine ⟨?_, fun q hq => (h.note q hq).diff, ?_⟩
  · apply homg_inj
    rw [← step_homg, ← h.face, (okSheet t).cycle, map_zero]
  · filter_upwards [clean_link z.1,(okSheet t).clean,eventually_cofinite_ne p] with q hc ht hq
    exact hc _ _ (h.note q hq) (ht ..)

lemma print_onto : Function.Surjective (printSheet (p := p) (M := M)) := by
  intro t
  have i (g) : spin M g (ink default t) = ink default t := by
    rw [← (okSheet t).act, Subsingleton.elim (g • (default : P _)) default]
  obtain ⟨z,hz⟩ := exists_homg _ i
  have j (q) : ∃ c, ∀ h, Link z c (margin q h default (b_root h _) t) := by
    by_cases h : q ≠ p
    · have e := (okSheet t).tracks q h default (b_root h _)
      rw [← hz] at e
      obtain ⟨c,hc⟩ := e.local_cochain (fun g hg => by
        rw [← (okSheet t).turn]
        exact congrArg (fun x => margin q h x (b_root h x) t) (Subsingleton.elim _ _))
      exact ⟨c,fun _ => hc⟩
    · exact ⟨0,fun hq => (h hq).elim⟩
  choose c hc using j
  have w : Written (z,c) t := ⟨hz.symm,hc⟩
  exact ⟨⟨_,w.mem⟩,(print_spec _).unique w⟩

end

/-! ### Comparing upper triangular sequence -/

variable (z : Visits p M) {X : Site p}

abbrev jotCocycle (g : Γ) := z.val (fun _ => g)
abbrev triangle := Shelf.upper (act M) (jotCocycle z)

def tag : ℤ →+ Col M 1 :=
  .mk' (fun n => n • (- homg z.val)) (fun _ _ => add_smul ..)

lemma tag_apply (n : ℤ) : tag z n = - (n • homg z.val) := smul_neg ..

lemma step_tag (n : ℤ) : step (tag z n) = 0 := by
  rw [tag_apply,map_neg,map_zsmul,step_homg,z.property.1,map_zero,smul_zero,neg_zero]

lemma spin_tag (n : ℤ) (g : Γ) : spin M g (tag z n) = tag z n := by
  rw [tag_apply,map_neg,map_zsmul,spin_homg]

def rod : M × ℤ →+ Col M 0 :=
  .mk' (fun x => (contract (step_tag z x.2) x.1).choose) (by
    intro x y
    apply vertex_ext _ 1
    · simp only [ContinuousMap.add_apply,(contract (step_tag z _) _).choose_spec.2]; rfl
    · simp only [map_add,(contract (step_tag z _) _).choose_spec.1]
      rw [Prod.snd_add,map_add])

lemma step_rod (v) : step (rod z v) = tag z v.2 := (contract (step_tag z _) _).choose_spec.1

lemma rod_eq (v) : rod z v (fun _ => 1) = v.1 := (contract (step_tag z _) _).choose_spec.2

lemma rod_inl (x : M) : rod z (x,0) = aug x := by
  refine vertex_ext ?_ 1 (rod_eq z _)
  rw [step_rod,step_aug]; exact map_zero _

lemma tag_edge (n : ℤ) (g : Γ) : tag z n ![1,g⁻¹] = -(n • jotCocycle z g) := by
  rw [tag_apply,ContinuousMap.neg_apply, ContinuousMap.smul_apply, homg_edge]

lemma spin_rod (g : Γ) (v) : rod z (triangle z g v) = spin M g (rod z v) := by
  symm
  rw [spin_vertex_iff g (by rw [step_rod,step_rod,spin_tag]; rfl),
    step_rod,tag_edge,rod_eq,rod_eq]
  change -(v.2 • _) = _ - (M.ρ g v.1 + v.2 • jotCocycle z g)
  abel

abbrev Plain (X : Site p) : Type := Shelf.sections Shelf.trivialAction X

def bookmark (a : Plain X) : Pad M 1 X :=
  ⟨fun x => tag z (a.val x),fun g x => by
    beta_reduce; rw [a.property g x, spin_tag]; rfl⟩

lemma bookmark_slip :
    bookmark z ⟨fun _ => 1,fun _ _ => rfl⟩ = Slip z := by
  apply atPad_ext; intro x
  rw [slip,map_neg,at_standard]
  change tag z 1 = _
  rw [tag_apply,one_smul]

lemma post_bookmark [DiscreteTopology M] (a : Plain X) :
    post (bookmark z a) = 0 := by
  refine sheet_ext (fun _ => step_tag ..) (fun q h x hx => ?_)
  have hj := (visits_test z.property.1).mpr (z.property.2 q h)
  rw [margin_post,map_zero]
  change jot q (tag z _) = 0
  rw [tag_apply,map_neg,map_zsmul,hj,smul_zero,neg_zero]

abbrev Ticket (X : Site p) : Type := Shelf.sections (triangle z) X

lemma ticket_exists (a : Plain X) (u : Pad M 0 X) (h : up u = bookmark z a) :
    ∃ s : Ticket z X, ∀ x, (s.val x).2 = a.val x := by
  let v (x : P X) := (atPad x u (fun _ => 1), a.val x)
  have hv (x) : rod z (v x) = atPad x u := by
    refine vertex_ext ?_ 1 (rod_eq ..)
    rw [step_rod, ← at_up,h]; rfl
  have eqv (g : Γ) (x : P X) : v (g • x) = triangle z g (v x) := by
    refine Prod.ext ?_ (a.property g x)
    rw [← rod_eq z, ← rod_eq z (triangle z g _), hv, atPad_act, spin_rod, hv]
  exact ⟨⟨v,eqv⟩,fun _ => rfl⟩

lemma ticket_empty (s : Ticket z X) (h : ∀ x, (s.val x).2 = 0) :
    ∃ t : Sections M X, ∀ x, (t.val x, (0 : ℤ)) = s.val x := by
  refine ⟨⟨fun x => (s.val x).1,fun g x => ?_⟩,fun x => Prod.ext rfl (h x).symm⟩
  beta_reduce; rw [s.property g x]
  change _ + (s.val x).2 • _ = _
  rw [h,zero_smul,add_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet
