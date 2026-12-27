module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RGlobal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.BoxPair

/-!
# Godement resolution: pairings

Ordered cup on resolutions, associative and natural. Comparison with the opposite
when one input is strict (in the image of `η`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K L : Type} [CommRing K] [CommRing L] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {B C D E F : Sheaf X} {A' B' C' : Sheaf Y} {f : CMap Y X} {k : ℤ}

namespace Pair
variable (p : A.Pair B C)

/-- Cup product on resolutions. -/
@[no_expose]
def R : A.R.Pair B.R C.R :=
  C.box.liftPair A.dr B.dr p

@[simp] theorem projR_R (z a b) :
    C.projR z (p.R z a b) = p z (A.projR z a) (B.projR z b) :=
  C.box.p_liftPair ..

theorem hR_R (z a b) :
    C.hR z (p.R z a b) =
      p.R z (A.hR z a) b + p.R z (A.η z (A.projR z ((A.R.stalk z).odd a))) (B.hR z b) :=
  C.box.h_liftPair ..

@[simp] theorem R_η (z a b) :
    p.R z (A.η.here z a) (B.η.here z b) = C.η z (p z a b) :=
  C.box.liftPair_η ..

theorem R_eq (q : A.R.Pair B.R C.R)
    (hp : ∀ z a b, C.projR z (q z a b) = p z (A.projR z a) (B.projR z b))
    (hh : ∀ z a b, C.hR z (q z a b) =
      q z (A.hR z a) b + q z (A.η z (A.projR z ((A.R.stalk z).odd a))) (B.hR z b)) :
    p.R = q :=
  (C.box.eq_liftPair _ _ _ _ hp hh).symm

@[simp] theorem R_add (q : A.Pair B C) : (p + q).R = p.R + q.R := by
  refine R_eq _ _ (by simp) ?_
  intros
  simp [hR_R]
  rw [add_add_add_comm]

def toR : A.Pair B C →+ A.R.Pair B.R C.R :=
  .mk' R R_add

@[simp] theorem R_zero : (0 : A.Pair B C).R = 0 := map_zero toR
@[simp] theorem R_neg : (-p).R = -p.R := map_neg toR p
@[simp] theorem R_sub (q : A.Pair B C) : (p - q).R = p.R - q.R := map_sub toR p q
@[simp] theorem R_tw (i) : (tw i p).R = tw i p.R := map_tw toR ..

theorem R_sum {I : Type*} (s : Finset I) (p : I → A.Pair B C) :
    (∑ i ∈ s, p i).R = ∑ i ∈ s, (p i).R := map_sum toR ..

@[simp] theorem R_smul [∀ x, Module K (C.stalk x)] [C.Linear K] (r : K) :
    (r • p).R = r • p.R := by
  apply R_eq
  · simp
  · simp [hR_R,smul_add]

@[simp] theorem R_compose (u : D.Hom A i) (v : E.Hom B j) (w : C.Hom F k) (e : i+j+k = 0) :
    (p.compose u v w e).R = p.R.compose u.R v.R w.R e := by
  apply R_eq
  · simp
  · intro z a b
    simp [hR_R]
    simp only [← tw_add_apply,DG.odd_par]
    rw [show k+i = -j by omega,show k+(j+i) = 0 by omega,tw_neg_apply]
    rfl

@[simp] theorem R_comp (u : D.Hom A) (v : E.Hom B) :
    (p.comp u v).R = p.R.comp u.R v.R := by simp [comp]

@[simp] theorem R_post (w : C.Hom F) :
    (p.post w).R = p.R.post w.R := by simp [post]

theorem R_natural (q : A'.Pair B' C')
    (u : A.Map f A' i) (v : B.Map f B' j) (w : C.Map f C' k) (e : i+j = k)
    (h : ∀ y a b, w y (p (f y) a b) = q y (u y ((A.stalk (f y)).par j a)) (v y b)) :
    ∀ y a b, w.R y (p.R (f y) a b) = q.R y (u.R y ((A.R.stalk (f y)).par j a)) (v.R y b) := by
  refine C'.box.sameBinary A.R f B.R f
    (fun h k => w.R.good (p.R.good h k))
    (fun h k => q.R.good (u.R.good (h.par j)) (v.R.good k)) ?_ ?_
  · simp [h]
  · intro y r ih a b
    simp [hR_R,ih,DG.odd_par]
    subst k
    simp only [tw_add_apply, tw_tw]
    rw [tw_comm j i]

theorem R_natural₀ (q : A'.Pair B' C')
    (u : A.Map f A') (v : B.Map f B') (w : C.Map f C')
    (h : ∀ y a b, w y (p (f y) a b) = q y (u y a) (v y b)) :
    ∀ y a b, w.R y (p.R (f y) a b) = q.R y (u.R y a) (v.R y b) :=
  p.R_natural q u v w rfl h

theorem R_assoc (q : C.Pair D F) (r : A.Pair E F) (s : B.Pair D E)
    (h : ∀ x a b c, q x (p x a b) c = r x a (s x b c)) (z a b c) :
    q.R z (p.R z a b) c = r.R z a (s.R z b c) := by
  refine F.box.sameParam
    (fun x (t : A.R.stalk x × B.R.stalk x × D.R.stalk x) => q.R x (p.R x t.1 t.2.1) t.2.2)
    (fun x t => r.R x t.1 (s.R x t.2.1 t.2.2)) ?_ ?_ ?_ z (a,b,c)
  · rintro x ⟨u,v,w⟩
    obtain ⟨a,ha,rfl⟩ := A.R.realize u
    obtain ⟨b,hb,rfl⟩ := B.R.realize v
    obtain ⟨c,hc,rfl⟩ := D.R.realize w
    exact ⟨_,_, q.R.good (p.R.good ha hb) hc, r.R.good ha (s.R.good hb hc),rfl,rfl,
      .of_forall fun x => ⟨(a x,b x,c x),rfl,rfl⟩⟩
  · simp [h]
  · intro x k ih
    simp only [Prod.forall] at ih ⊢
    simp [hR_R,← ih,add_assoc]

section
variable [∀ x, Module K (A.stalk x)] [∀ x, Module K (B.stalk x)] [A.Linear K] [B.Linear K]
  {p}

theorem Balanced.R (h : p.Balanced K) : p.R.Balanced K := by
  intro x s
  have : p.comp (A.scale K s) B.id = p.comp A.id (B.scale K s) := by
    ext x a b; exact h x s a b
  replace this := congrArg Pair.R this
  simp only [R_comp,Map.R_id,Map.R_scale] at this
  exact fun a b => congrArg (fun q => q x a b) this

theorem Bilinear.R [∀ x, Module K (C.stalk x)] [C.Linear K] (h : p.Bilinear K) :
    p.R.Bilinear K := by
  have aux (s : K) := p.R_natural₀ p (A.scale K s) B.id (C.scale K s)
    (fun x a b => (h.smul_left x s a b).symm)
  simp only [Map.R_id,Map.R_scale] at aux
  intro x
  exact ⟨fun s a b => (aux s x a b).symm,
    fun s a b => (h.balanced.R x s a b).symm.trans (aux s x a b).symm⟩

end

@[simp] theorem hR_η_left (z a b) :
    C.hR z (p.R z (A.η.here z a) b) = p.R z (A.η z ((A.stalk z).odd a)) (B.hR z b) := by
  simp [hR_R]

@[simp] theorem hR_η_right (z a b) :
    C.hR z (p.R z a (B.η.here z b)) = p.R z (A.hR z a) (B.η z b) := by
  simp [hR_R]

theorem projR_flip (z b a) :
    C.projR z (p.R.flip z b a) = p.flip z (B.projR z b) (A.projR z a) := by
  induction b using DG.induction with
  | deg i b hb =>
    rw [flip_apply, DG.Pair.flip_left _ hb,flip_apply,
      DG.Pair.flip_left _ ((B.projR z).deg₀ hb)]
    simp
  | add _ _ h h' =>
    simp only [map_add,AddMonoidHom.add_apply,h,h']

theorem hR_flip_η_left (z b a) :
    C.hR z (p.R.flip z (B.η z b) a) =
      p.R.flip z (B.η z ((B.stalk z).odd b)) (A.hR z a) := by
  induction b using DG.induction with
  | deg i b hb =>
    rw [flip_apply,DG.Pair.flip_left _ ((B.η z).deg₀ hb),
      DG.Pair.flip_left _ ((B.η z).deg₀ (DG.deg_odd.mpr hb))]
    simp [hb.odd]
  | add _ _ h h' =>
    simp only [map_add,AddMonoidHom.add_apply,h,h']

/-- Compatibility with the opposite on strict inputs. -/
theorem R_flip_η_left :
    ∀ z b a, p.flip.R z (B.η z b) a = p.R.flip z (B.η z b) a := by
  refine C.box.sameBinary B (CMap.id X) A.R (CMap.id X)
    (fun h => p.flip.R.good (B.η.good h))
    (fun h => p.R.flip.good (B.η.good h)) ?_ ?_
  · intros; rw [projR_R,projR_flip]
  · intro z r ih b a
    rw [hR_η_left,hR_flip_η_left,ih]

theorem R_flip_η_right (z b a) :
    p.flip.R z b (A.η z a) = p.R.flip z b (A.η z a) := by
  induction a using DG.induction with
  | deg i a ha =>
    have := p.flip.R_flip_η_left z a ((B.R.stalk z).par i b)
    have k := (A.η z).deg₀ ha
    rw [flip_flip,flip_apply,DG.Pair.flip_left _ k,DG.par_par] at this
    rw [flip_apply,DG.Pair.flip_right _ k,this]
  | add _ _ h h' => simp only [map_add,h,h']

theorem R_left (s) (hs : A.Γ.Deg i s) (cs) :
    (p.left s hs cs).R = p.R.left _ (A.η.Γ.deg₀ hs) (A.η.Γ.cycle cs) := by
  apply Map.R_eq
  · intro z b; rw [left_apply,left_apply,projR_R]; simp
  · intro z b
    rw [left_apply,left_apply,Map.Γ_apply,hR_η_left]
    have m : (A.stalk z).Deg i (s z) := (A.eval z).deg₀ hs
    simp [m.odd]

theorem R_right (t) (ht : B.Γ.Deg i t) (ct) :
    (p.right t ht ct).R = p.R.right _ (B.η.Γ.deg₀ ht) (B.η.Γ.cycle ct) := by
  rw [right,right,R_left]
  ext z a
  exact p.R_flip_η_left z (t z) a

theorem R_left_apply (s) (hs : A.Γ.Deg i s) (cs z b) :
    (p.left s hs cs).R z b = p.R z (A.η z (s z)) b := by rw [R_left]; rfl

theorem R_right_apply (t) (ht : B.Γ.Deg i t) (ct z a) :
    (p.right t ht ct).R z a = p.R z ((A.R.stalk z).par i a) (B.η z (t z)) := by
  rw [R_right,right_apply]; rfl

/-- Strict unit, not necessarily a cycle. -/
theorem R_unit_left (p : A.Pair B B) {s : A.Γ}
    (hs : A.Γ.Deg 0 s) (h : ∀ x b, p x (s x) b = b) :
    ∀ x b, p.R x (A.η x (s x)) b = b := by
  refine B.box.sameUnary B.R (CMap.id X)
    (fun k => p.R.good (A.η.good (s.good _)) k) (fun k => k) (by simp [h]) ?_
  intro x r ih b
  have m : (A.stalk x).Deg 0 (s x) := (A.eval x).deg₀ hs
  simp [m.odd,ih]

theorem R_unit_right (p : A.Pair B A) {t : B.Γ} (h : ∀ x a, p x a (t x) = a) :
    ∀ x a, p.R x a (B.η x (t x)) = a := by
  refine A.box.sameUnary A.R (.id _) (fun k => p.R.good k (B.η.good (t.good _)))
    (fun k => k) (by simp [h]) ?_
  intro x r ih a
  rw [hR_η_right,ih]

theorem R_faithful : Function.Injective (R : A.Pair B C → _) := by
  intro p q e
  ext z a b
  apply C.injective_η z
  rw [← R_η,e,R_η]

theorem R_pull (f : CMap Y X) :
    ∀ y a b, (C.toPull f).R y (p.R (f y) a b) =
      (p.pull f).R y ((A.toPull f).R y a) ((B.toPull f).R y b) :=
  p.R_natural₀ _ _ _ _ (fun _ _ _ => rfl)

theorem R_congr_local (q : A.Pair B C) (h : ∀ᶠ z in 𝓝 x, p z = q z) :
    p.R x = q.R x := by
  ext a b
  let P z (c d : C.R.stalk z) :=
    (∀ᶠ w in 𝓝 z, p w = q w) ∧ ∃ a b, p.R z a b = c ∧ q.R z a b = d
  refine C.box.same P ?_ ?_ ?_ x _ _ ⟨h,a,b,rfl,rfl⟩
  · rintro z _ _ ⟨e,a,b,rfl,rfl⟩
    obtain ⟨s,hs,rfl⟩ := A.R.realize a
    obtain ⟨t,ht,rfl⟩ := B.R.realize b
    exact ⟨_,_,p.R.good hs ht,q.R.good hs ht,rfl,rfl,
      e.eventually_nhds.mono fun _ k => ⟨k,_,_,rfl,rfl⟩⟩
  · rintro z _ _ ⟨e,a,b,rfl,rfl⟩
    rw [projR_R,projR_R,e.self_of_nhds]
  · rintro z r ih _ _ ⟨e,a,b,rfl,rfl⟩
    rw [hR_R,hR_R,map_add,map_add]
    exact congrArg₂ (·+·) (ih _ _ ⟨e,_,_,rfl,rfl⟩) (ih _ _ ⟨e,_,_,rfl,rfl⟩)

section Global
variable {U : Set X} {V : Set Y}

abbrev RΓ : A.RΓ.Pair B.RΓ C.RΓ := p.R.Γ

abbrev Ron (U : Set X) : (A.RΓOn U).Pair (B.RΓOn U) (C.RΓOn U) := p.R.on U

theorem RΓ_apply (s t z) : p.RΓ s t z = p.R z (s z) (t z) := rfl
theorem Ron_apply (U) (s t z) : p.Ron U s t z = p.R z (s z) (t z) := rfl

@[simp] theorem RΓ_η (s t) : p.RΓ (A.η.Γ s) (B.η.Γ t) = C.η.Γ (p.Γ s t) :=
  Sheaf.Γ.ext fun _ => p.R_η ..

@[simp] theorem Ron_η (U) (s t) : p.Ron U (A.η.on U s) (B.η.on U t) = C.η.on U (p.on U s t) :=
  Sheaf.Γ.ext fun _ => p.R_η ..

@[simp] theorem evR_RΓ (z s t) : C.evR z (p.RΓ s t) = p z (A.evR z s) (B.evR z t) :=
  p.projR_R ..

@[simp] theorem RΓ_left (s) (hs : A.Γ.Deg i s) (cs) :
    (p.left s hs cs).RΓ = p.RΓ.left _ (A.η.Γ.deg₀ hs) (A.η.Γ.cycle cs) := by
  rw [Map.RΓ,R_left,left_Γ]

@[simp] theorem RΓ_right (t) (ht : B.Γ.Deg i t) (ct) :
    (p.right t ht ct).RΓ = p.RΓ.right _ (B.η.Γ.deg₀ ht) (B.η.Γ.cycle ct) := by
  rw [Map.RΓ,R_right,right_Γ]

theorem RΓ_flip_η_left (t s) :
    p.flip.RΓ (B.η.Γ t) s = p.RΓ.flip (B.η.Γ t) s := by
  rw [RΓ,RΓ,← flip_Γ]
  exact Sheaf.Γ.ext fun _ => p.R_flip_η_left ..

theorem RΓ_flip_η_right (t s) :
    p.flip.RΓ t (A.η.Γ s) = p.RΓ.flip t (A.η.Γ s) := by
  rw [RΓ,RΓ,← flip_Γ]
  exact Sheaf.Γ.ext fun _ => p.R_flip_η_right ..

theorem RΓ_natural (q : A'.Pair B' C')
    (u : A.Map f A' i) (v : B.Map f B' j) (w : C.Map f C' k) (e : i+j = k)
    (h : ∀ y a b, w y (p (f y) a b) = q y (u y ((A.stalk (f y)).par j a)) (v y b))
    (s t) :
    w.RΓ (p.RΓ s t) = q.RΓ (u.RΓ (A.RΓ.par j s)) (v.RΓ t) := by
  ext
  simp only [Map.RΓ_apply,RΓ_apply,Sheaf.Γ.par_apply]
  exact p.R_natural q u v w e h ..

theorem RΓ_natural₀ (q : A'.Pair B' C')
    (u : A.Map f A') (v : B.Map f B') (w : C.Map f C')
    (h : ∀ y a b, w y (p (f y) a b) = q y (u y a) (v y b)) (s t) :
    w.RΓ (p.RΓ s t) = q.RΓ (u.RΓ s) (v.RΓ t) :=
  p.RΓ_natural q u v w rfl h s t

theorem RΓOn_natural (q : A'.Pair B' C')
    (u : A.Map f A' i) (v : B.Map f B' j) (w : C.Map f C' k) (e : i+j = k)
    (h : ∀ y a b, w y (p (f y) a b) = q y (u y ((A.stalk (f y)).par j a)) (v y b))
    (m : Set.MapsTo f V U) (s t) :
    w.RΓOn m (p.Ron U s t) = q.Ron V (u.RΓOn m ((A.RΓOn U).par j s)) (v.RΓOn m t) := by
  ext y
  rw [Map.RΓOn_apply,Ron_apply,Ron_apply,Map.RΓOn_apply,Map.RΓOn_apply,Sheaf.Γ.par_apply]
  exact p.R_natural q u v w e h ..

theorem RΓ_assoc (q : C.Pair D F) (r : A.Pair E F) (s : B.Pair D E)
    (h : ∀ x a b c, q x (p x a b) c = r x a (s x b c)) (a b c) :
    q.RΓ (p.RΓ a b) c = r.RΓ a (s.RΓ b c) :=
  Sheaf.Γ.ext fun _ => p.R_assoc q r s h ..

@[simp] theorem RΓ_compose (u : D.Hom A i) (v : E.Hom B j) (w : C.Hom F k) (e : i+j+k = 0) :
    (p.compose u v w e).RΓ = p.RΓ.compose u.RΓ v.RΓ w.RΓ e := by
  rw [RΓ,R_compose,compose_Γ]

@[simp] theorem RΓ_comp (u : D.Hom A) (v : E.Hom B) :
    (p.comp u v).RΓ = p.RΓ.comp u.RΓ v.RΓ := by rw [RΓ,R_comp,comp_Γ]

@[simp] theorem RΓ_post (w : C.Hom F) :
    (p.post w).RΓ = p.RΓ.post w.RΓ := by rw [RΓ,R_post,post_Γ]

theorem RΓ_faithful : Function.Injective (RΓ : A.Pair B C → _) := by
  intro p q e
  ext z a b
  obtain ⟨s,rfl⟩ := A.evR_surjective z a
  obtain ⟨t,rfl⟩ := B.evR_surjective z b
  rw [← evR_RΓ,e,evR_RΓ]

theorem RCompare_Ron (U) (s t) :
    C.RCompare U (p.Ron U s t) =
      (p.pull (.subtype U)).RΓ (A.RCompare U s) (B.RCompare U t) :=
  Sheaf.Γ.ext fun _ => p.R_pull ..

variable [∀ x, Module K (A.stalk x)] [∀ x, Module K (B.stalk x)] [∀ x, Module K (C.stalk x)]
  [A.Linear K] [B.Linear K] [C.Linear K] {p}

theorem Bilinear.RΓ (h : p.Bilinear K) : p.RΓ.Bilinear K := h.R.Γ

theorem Bilinear.Ron (h : p.Bilinear K) (U) : (p.Ron U).Bilinear K := h.R.on U

end Global

end Pair

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
