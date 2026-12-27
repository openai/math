module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RGlobal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.SES

/-!
# Exactness on resolutions and on their sections

Induction on degree with the free postbox property. We also do a local version
and allow the first arrow to be over an injective map of spaces.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K L : Type} [CommRing K] [CommRing L] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {B : Sheaf Y} {C : Sheaf Y} {D : Sheaf X}
  {f : CMap Y X} {g : CMap Z Y}
  {U : Set X} {V W : Set Y} {k : ℤ}

theorem Box.postAlong {d : DR A D} (H : Box d)
    {I : Type} {g : I → X} (inj : Function.Injective g)
    {a : ∀ t, A.stalk (g t)} {b : ∀ t, D.stalk (g t)}
    (da : ∀ t, (A.stalk _).Deg k (a t))
    (db : ∀ t, (D.stalk _).Deg (k-1) (b t))
    (pb : ∀ t, d.p _ (b t) = 0) (hb : ∀ t, d.h _ (b t) = 0) :
    ∃ s, D.Γ.Deg k s ∧ (∀ t, d.p _ (s (g t)) = a t) ∧ (∀ t, d.h _ (s (g t)) = b t) := by
  have aux (z : Set.range g) : ∃ u v, (A.stalk z).Deg k u ∧
      (D.stalk z).Deg (k-1) v ∧ d.p _ v = 0 ∧ d.h _ v = 0 ∧
      ∀ t, g t = z → HEq u (a t) ∧ HEq v (b t) := by
    obtain ⟨_,t,rfl⟩ := z
    exact ⟨_,_,da t,db t,pb t,hb t,fun t' e => by obtain rfl := inj e; exact ⟨.refl _,.refl _⟩⟩
  choose u v du dv p h e using aux
  obtain ⟨s,ds,p,h⟩ := H.postPartial du dv p h
  refine ⟨s,ds,fun t => ?_,fun t => ?_⟩
  · exact (p ⟨_,t,rfl⟩).trans (eq_of_heq (e _ t rfl).1)
  · exact (h ⟨_,t,rfl⟩).trans (eq_of_heq (e _ t rfl).2)

namespace Map
variable (u : A.Map f B i) (v : B.Hom C j)

theorem R_hd (y a) :
    u.R y (A.hR _ ((A.R.stalk _).d a)) = B.hR y ((B.R.stalk y).d (u.R y a)) := by
  rw [DG.Hom.d_apply,map_tw,u.hR_R,tw_tw]

private theorem lift_post_step
    (openV : IsOpen V) (inj : Set.InjOn f V)
    (exactV : ∀ y ∈ V, Function.Exact (u y) (v y))
    (lower : ∀ y ∈ V, ∀ b, (B.R.stalk y).Deg (k-1) b → v.R y b = 0 → ∃ a, u.R y a = b)
    (w) (g : ∀ y ∈ V, B.R.Good y w)
    (dw : ∀ y ∈ V, (B.R.stalk y).Deg k (w y))
    (e : ∀ y ∈ V, v.R y (w y) = 0) :
    ∃ s : A.RΓ, ∀ y ∈ V, u.R y (s (f y)) = w y := by
  have pa (y : V) : ∃ a, (A.stalk (f y)).Deg (k-i) a ∧ u y a = B.projR y (w y) :=
    (u y).lift_deg ((B.projR y).deg₀ (dw y y.property)) ((exactV y y.property _).mp (by
      rw [← v.projR_R,e y y.property,map_zero]))
  have ha (y : V) : ∃ b, (A.R.stalk (f y)).Deg (k-i-1) b ∧
      A.projR _ b = 0 ∧ A.hR _ b = 0 ∧ tw i (u.R y b) = B.hR y (w y) := by
    have d := (B.dr.h_deg (dw y y.property)).tw i
    obtain ⟨b,db,eb⟩ := (u.R y).lift_deg d (lower y y.property _ d (by
      have m := v.hR_R y (w y)
      rw [e y y.property,map_zero] at m
      simpa using m.symm))
    refine ⟨_,(A.dr.h_deg db.d).cast (by omega),A.dr.ph ..,A.dr.hh ..,?_⟩
    rw [R_hd,eb,map_tw,map_tw,tw_tw,B.dr.hdh]
  choose a da ea using pa
  choose b db pb hb eb using ha
  obtain ⟨s,_,p,h⟩ := A.box.postAlong (g:=fun y : V => f y)
    (fun y z e => Subtype.ext (inj y.property z.property e)) da db pb hb
  refine ⟨s,fun y hy => B.box.detect_eq (u.R.good (s.good (f y))) (g y hy) ?_⟩
  filter_upwards [openV.mem_nhds hy] with z hz
  rw [u.projR_R,u.hR_R,p ⟨z,hz⟩,h ⟨z,hz⟩]
  exact ⟨ea ⟨z,hz⟩,eb ⟨z,hz⟩⟩

section

variable (openV : IsOpen V) (inj : Set.InjOn f V)
  (exactV : ∀ y ∈ V, Function.Exact (u y) (v y))

include openV inj exactV

theorem exact_R_local : ∀ y ∈ V, Function.Exact (u.R y) (v.R y) := by
  have aux (k) : ∀ y ∈ V, ∀ b, (B.R.stalk y).Deg k b → v.R y b = 0 → ∃ a, u.R y a = b := by
    obtain ⟨l,low⟩ := B.R.exists_ge
    induction k using ascend (bound:=l) with
    | low k e =>
      intro y _ b db _
      rw [low y e db]
      exact ⟨0,map_zero _⟩
    | step k ih =>
      intro y hy b db eb
      obtain ⟨w,g,dw,rfl⟩ := B.R.realize_deg db
      obtain ⟨W,hW,oW,yW⟩ := mem_nhds_iff.mp
        ((show ∀ᶠ z in 𝓝 y, z ∈ V from openV.mem_nhds hy).and
          (g.eventually.and ((v.R.good g).eq_zero eb)))
      have sub : W ⊆ V := fun _ h => (hW h).1
      obtain ⟨s,e⟩ := lift_post_step u v oW (inj.mono sub)
        (fun z h => exactV z (sub h)) (fun z h => ih z (sub h))
        w (fun _ h => (hW h).2.1) (fun z _ => dw z) (fun _ h => (hW h).2.2)
      exact ⟨_,e y yW⟩
  intro y hy
  refine DG.exact_of_deg ?_ (fun k => aux k y hy)
  have m : (v.compose u).R y = 0 := R_zero_local _ (by
    filter_upwards [openV.mem_nhds hy] with z hz
    exact DG.Hom.ext (exactV z hz).apply_apply_eq_zero)
  rw [R_compose] at m
  exact DFunLike.congr_fun m

theorem exact_RΓOn_local (h : Set.MapsTo f V U) :
    Function.Exact (u.RΓOn h) (v.Ron V) := by
  have ex := u.exact_R_local v openV inj exactV
  refine DG.exact_of_deg
    (fun s => Sheaf.Γ.ext fun z => (ex z z.property).apply_apply_eq_zero _) ?_
  intro k t dt et
  obtain ⟨s,e⟩ := lift_post_step u v (k:=k) openV inj exactV
    (fun y h b _ => (ex y h b).mp)
    t.pad (fun _ => t.pad_good openV)
    (fun y hy => by rw [t.pad_of_mem hy]; exact (Sheaf.Γ.deg_iff t).mp dt ⟨y,hy⟩)
    (fun y hy => by
      rw [t.pad_of_mem hy]
      have := DFunLike.congr_fun et ⟨y,hy⟩
      exact this)
  refine ⟨A.R.res U s,Sheaf.Γ.ext fun z => ?_⟩
  exact (e z z.property).trans (t.pad_of_mem z.property)

end

theorem exact_RΓ (inj : Function.Injective f) (exactV : ∀ y, Function.Exact (u y) (v y)) :
    Function.Exact u.RΓ v.RΓ := by
  have ex (y) := u.exact_R_local v isOpen_univ inj.injOn (fun y _ => exactV y) y trivial
  refine DG.exact_of_deg
    (fun s => Sheaf.Γ.ext fun y => (ex y).apply_apply_eq_zero _) ?_
  intro k t dt et
  obtain ⟨s,e⟩ := lift_post_step u v isOpen_univ inj.injOn (fun y _ => exactV y)
    (fun y _ b _ => (ex y b).mp) t (fun y _ => t.good y)
    (fun y _ => (Sheaf.Γ.deg_iff t).mp dt y)
    (fun y _ => DFunLike.congr_fun et y)
  exact ⟨s, Sheaf.Γ.ext fun y => e y trivial⟩

private theorem surj_exact {y} (surj : Function.Surjective (u y)) :
    Function.Exact (u y) ((0 : B.Hom B) y) :=
  fun b => ⟨fun _ => surj b,fun _ => rfl⟩

theorem surjective_R_local (openV : IsOpen V) (inj : Set.InjOn f V)
    (surj : ∀ y ∈ V, Function.Surjective (u y)) :
    ∀ y ∈ V, Function.Surjective (u.R y) := by
  have m := u.exact_R_local _ openV inj (fun y h => surj_exact u (surj y h))
  rw [R_zero] at m
  exact fun y hy b => (m y hy b).mp rfl

theorem surjective_RΓOn_local (openV : IsOpen V) (inj : Set.InjOn f V)
    (surj : ∀ y ∈ V, Function.Surjective (u y)) (h : Set.MapsTo f V U) :
    Function.Surjective (u.RΓOn h) := by
  intro t
  apply (u.exact_RΓOn_local _ openV inj (fun y h => surj_exact u (surj y h)) h t).mp
  rw [Ron,R_zero]; rfl

theorem Surjective.RΓ_of_injective {u : A.Map f B i} (s : u.Surjective)
    (inj : Function.Injective f) : Function.Surjective u.RΓ := by
  intro t
  apply (u.exact_RΓ _ inj (fun y => surj_exact u (s y)) t).mp
  rw [RΓ_zero]; rfl

end Map

section

variable {A' : Sheaf X} {u : A.Hom A' i} {v : A'.Hom D j}

theorem ExactHom.R (h : ExactHom u v) : ExactHom u.R v.R :=
  fun x => u.exact_R_local v isOpen_univ (Set.injOn_id _) (fun z _ => h z) x trivial

theorem ExactHom.RΓ (h : ExactHom u v) : Function.Exact u.RΓ v.RΓ :=
  u.exact_RΓ v Function.injective_id h

theorem ExactHom.Ron (h : ExactHom u v) (o : IsOpen U) :
    Function.Exact (u.Ron U) (v.Ron U) :=
  u.exact_RΓOn_local v o (Set.injOn_id _) (fun z _ => h z) (Set.mapsTo_id _)

namespace Map

theorem Injective.R (h : u.Injective) : u.R.Injective := by
  rw [injective_iff_exactHom_zero] at h ⊢
  simpa using h.R

theorem Injective.RΓ (h : u.Injective) : Function.Injective u.RΓ := h.R.Γ

theorem Injective.Ron (h : u.Injective) (U) : Function.Injective (u.Ron U) :=
  (show (u.R.pull (.subtype U)).Injective from fun _ => h.R _).Γ

theorem Surjective.R (h : u.Surjective) : u.R.Surjective :=
  fun x => u.surjective_R_local isOpen_univ (Set.injOn_id _) (fun z _ => h z) x trivial

theorem Surjective.RΓ (h : u.Surjective) : Function.Surjective u.RΓ :=
  h.RΓ_of_injective Function.injective_id

theorem Surjective.Ron (h : u.Surjective) (o : IsOpen U) : Function.Surjective (u.Ron U) :=
  u.surjective_RΓOn_local o (Set.injOn_id _) (fun z _ => h z) (Set.mapsTo_id _)

theorem Bijective.R (h : u.Bijective) : u.R.Bijective := R_bijective_of_bijective h

end Map

namespace SES
variable {u : A.Hom A'} {v : A'.Hom D}

theorem R (s : SES u v) : SES u.R v.R :=
  ⟨s.injective.R,s.exact.R,s.surjective.R⟩

theorem RΓ (s : SES u v) : DG.SES u.RΓ v.RΓ :=
  ⟨s.injective.RΓ,s.exact.RΓ,s.surjective.RΓ⟩

theorem Ron (s : SES u v) (o : IsOpen U) : DG.SES (u.Ron U) (v.Ron U) :=
  ⟨s.injective.Ron _,s.exact.Ron o,s.surjective.Ron o⟩

end SES
end

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
