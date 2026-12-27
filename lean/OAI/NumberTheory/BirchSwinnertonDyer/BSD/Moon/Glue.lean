module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Land.Sum

/-!
Batched local statements using binary disjoint unions.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

variable {X Y U V : Land}

open Land sum

/-- Package local witnesses into one surjective étale map if the
condition combines over binary disjoint unions. -/
theorem et_cover_one (P : ∀ ⦃V⦄, (V ⟶ X) → Prop)
    (init : IsEmpty X.Pt → P (𝟙 X))
    (step : ∀ ⦃U V⦄ (f : sum U V ⟶ X), Et f →
      P (inl ≫ f) → P (inr ≫ f) → P f)
    (h : ∀ x : X.Pt, ∃ (V : Land) (f : V ⟶ X), Et f ∧ P f ∧ x ∈ Set.range f) :
    ∃ (V : Land) (f : V ⟶ X), Et f ∧ Function.Surjective f ∧ P f := by
  classical
  cases isEmpty_or_nonempty X.Pt with
  | inl he => exact ⟨X,𝟙 _,Et.id _,Function.surjective_id,init he⟩
  | inr hn =>
    let Good (W : X.scm.Opens) :=
      ∃ (V : Land) (f : V ⟶ X), Et f ∧ P f ∧ ∀ x, x.top ∈ W → x ∈ Set.range f
    have cov (x : X.Pt) : ∃ W, Good W ∧ x.top ∈ W := by
      obtain ⟨V,f,hf,p,hx⟩ := h x
      obtain ⟨W,hW⟩ := hf.locus
      rw [hW] at hx
      exact ⟨W,⟨V,f,hf,p,by rw [hW]; exact fun _ h => h⟩,hx⟩
    obtain ⟨W₀,h₀,-⟩ := cov hn.some
    obtain ⟨W,⟨V,f,hf,p,w⟩,m⟩ :=
      wellFounded_gt.has_min {W | Good W} ⟨W₀,h₀⟩
    refine ⟨V,f,hf,fun x => w x ?_,p⟩
    obtain ⟨Z,⟨S,g,hg,q,z⟩,hx⟩ := cov x
    by_contra e
    refine m (W ⊔ Z) ⟨_, desc f g, et_desc hf hg, step _ (et_desc hf hg) (by simpa) (by simpa), ?_⟩
      (lt_of_le_not_ge le_sup_left (fun k => e (k (Or.inr hx))))
    rintro y (hy|hy)
    · obtain ⟨v,rfl⟩ := w y hy
      exact ⟨inl v,by rw [←comp_apply,inl_desc]⟩
    · obtain ⟨s,rfl⟩ := z y hy
      exact ⟨inr s,by rw [←comp_apply,inr_desc]⟩

namespace Box

private theorem glue_fn {T : (sum U V).Pt → Sort*}
    (u : ∀ x, T (inl x)) (v : ∀ y, T (inr y)) :
    ∃ w : ∀ p, T p, (∀ x, w (inl x) = u x) ∧ (∀ y, w (inr y) = v y) := by
  let g : U.Pt ⊕ V.Pt → (sum U V).Pt := Sum.elim inl inr
  have hg : Function.Bijective g := by
    constructor
    · rintro (x|x) (y|y) h
      · rw [(op_inl U V).injective h]
      · exact (sum.ne _ _ h).elim
      · exact (sum.ne _ _ h.symm).elim
      · rw [(op_inr U V).injective h]
    · intro p
      rcases either p with ⟨x,rfl⟩|⟨y,rfl⟩
      · exact ⟨.inl x,rfl⟩
      · exact ⟨.inr y,rfl⟩
  let z : ∀ a, T (g a)
    | .inl x => u x
    | .inr y => v y
  obtain ⟨w,hw⟩ := (Equiv.piCongrLeft T (Equiv.ofBijective g hg)).symm.surjective z
  exact ⟨w,fun x => congrFun hw (.inl x),fun y => congrFun hw (.inr y)⟩

private theorem loc_binary (U V : Land) : Loc (sum U V)
    (fun _ f => (∃ a, f = a ≫ inl) ∨ ∃ b, f = b ≫ inr) := by
  refine ⟨fun _ f _ k z => ?_⟩
  rcases either (f z) with ⟨x,h⟩|⟨y,h⟩
  · obtain ⟨_,p,q,w,hq,e,-,rfl⟩ := (op_inl U V).et.common f h
    exact k q hq (.inl ⟨p,e.symm⟩) w
  · obtain ⟨_,p,q,w,hq,e,-,rfl⟩ := (op_inr U V).et.common f h
    exact k q hq (.inr ⟨p,e.symm⟩) w

theorem glue_section (A : Box (sum U V))
    (u : (pull inl A).sec) (v : (pull inr A).sec) :
    ∃ w : A.sec, A.res inl w = u ∧ A.res inr w = v := by
  obtain ⟨w,h,k⟩ := glue_fn (T := fun p => A.stalk p) u v
  refine ⟨⟨w,A.descent _ ((loc_binary U V).mono ?_)⟩,sec.ext h,sec.ext k⟩
  rintro _ _ (⟨a,rfl⟩|⟨b,rfl⟩)
  · exact (u.glPull.res a).congr fun x => (h (a x)).symm
  · exact (v.glPull.res b).congr fun x => (k (b x)).symm

private theorem binary_gl {A B : Box (sum U V)} (w : ∀ p, homAt A B p)
    (h : GlMap (pull inl A) (pull inl B) (fun x => w (inl x)))
    (k : GlMap (pull inr A) (pull inr B) (fun x => w (inr x))) :
    GlMap A B w := by
  have r := (loc_binary U V).mono (Q := fun _ f => ∀ s,
    A.Gl f s → B.Gl f (fun x => w (f x) (s x))) (by
      rintro _ _ (⟨a,rfl⟩|⟨b,rfl⟩)
      · exact fun s => h (f := a) (s := s)
      · exact fun s => k (f := b) (s := s))
  intro _ f _ hs
  exact B.descent _ ((r.res f).mono fun _ g hg => hg _ (hs.res g))

theorem glue_raw (A B : Box (sum U V))
    (u : (pull inl A).raw (pull inl B)) (v : (pull inr A).raw (pull inr B)) :
    ∃ w : A.raw B, rp inl w = u ∧ rp inr w = v := by
  obtain ⟨w,h,k⟩ := glue_fn (T := fun p => homAt A B p) u v
  refine ⟨⟨w,binary_gl w (funext h ▸ u.gl) (funext k ▸ v.gl),?_⟩,raw.ext h,raw.ext k⟩
  obtain ⟨s,hs⟩ := Plate.DG.joint_iff.mp u.joint
  obtain ⟨t,ht⟩ := Plate.DG.joint_iff.mp v.joint
  refine Plate.DG.joint_iff.mpr ⟨s ∪ t,fun i hi p => ?_⟩
  rw [Finset.mem_union,not_or] at hi
  rcases either p with ⟨x,rfl⟩|⟨y,rfl⟩
  · rw [h]
    exact hs i hi.1 x
  · rw [k]
    exact ht i hi.2 y

/-- Batch local choices of a section satisfying pointwise constraints. -/
theorem patch_section (A : Box X) (P : ∀ x, A.stalk x → Prop)
    (cov : ∀ R : X.Pt → Prop, (∀ ⦃V⦄ (f : V ⟶ X), Et f →
      ∀ s : (pull f A).sec, (∀ x, P (f x) (s x)) → ∀ x, R (f x)) → ∀ x, R x) :
    ∃ (V : Land) (f : V ⟶ X), Et f ∧ Function.Surjective f ∧
      ∃ s : (pull f A).sec, ∀ x, P (f x) (s x) := by
  apply et_cover_one (fun _ f => ∃ s : (pull f A).sec, ∀ x, P (f x) (s x))
  · exact fun _ => ⟨0,fun x => isEmptyElim x⟩
  · rintro U V f _ ⟨u,hu⟩ ⟨v,hv⟩
    obtain ⟨w,rfl,rfl⟩ := glue_section (pull f A) u v
    refine ⟨w,fun p => ?_⟩
    rcases either p with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact hu x
    · exact hv y
  · exact cov _ fun V f hf s hs x => ⟨V,f,hf,⟨s,hs⟩,x,rfl⟩

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
