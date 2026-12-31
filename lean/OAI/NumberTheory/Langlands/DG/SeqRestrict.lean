module

public import OAI.NumberTheory.Langlands.DG.SeqChange

/-!
# Restricting presentations to a target subcategory
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.seq

open CategoryTheory Limits

section

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  (I : B ⥤ D) [I.Full] [I.Faithful]

lemma roofs_of_post (F : C ⥤ B) (r : HasRoofs (F ⋙ I)) : HasRoofs F := by
  intro X Y f
  obtain ⟨z,s,g,h,e⟩ := @r X Y (I.map f)
  change IsIso (I.map (F.map s)) at h
  exact ⟨z,s,g,isIso_of_reflects_iso _ I,I.map_injective (by rw [Functor.map_comp]; exact e)⟩

lemma roofs_sub (F : C ⥤ B) (J : C ⥤ A) [J.Full] (Q : A ⥤ D)
    (r : HasRoofs Q) (s : Q.EssSurj) (e : F ⋙ I = J ⋙ Q)
    (sub : ∀ x y, Nonempty (Q.obj x ≅ I.obj y) → ∃ c, J.obj c = x) :
    HasRoofs F ∧ F.EssSurj := by
  have h c : I.obj (F.obj c) = Q.obj (J.obj c) := congrArg (fun G => G.obj c) e
  constructor
  · apply roofs_of_post I
    rw [e]
    intro X Y f
    obtain ⟨z,s,g,u,d⟩ := @r (J.obj X) (J.obj Y) f
    obtain ⟨z,rfl⟩ := sub z (F.obj X) ⟨asIso (Q.map s) ≪≫ eqToIso (h X).symm⟩
    obtain ⟨s,rfl⟩ := J.map_surjective s
    obtain ⟨g,rfl⟩ := J.map_surjective g
    exact ⟨z,s,g,u,d⟩
  · constructor
    intro y
    obtain ⟨x,⟨a⟩⟩ := s.mem_essImage (I.obj y)
    obtain ⟨z,rfl⟩ := sub x y ⟨a⟩
    exact ⟨z,⟨I.preimageIso (eqToIso (h z) ≪≫ a)⟩⟩

end

variable {R D : DGCat.{0}} {P : Diag seq R → Prop} {S : D.Obj → Prop}

/-- Scripts presenting objects of a given subclass of the target. -/
def restrict (P : Diag seq R → Prop) (j : Enh R D) (S : D.Obj → Prop)
    (X : Diag seq R) : Prop :=
  P X ∧ ∃ Y, ∃ u : j.comp X ⟶ Y, IsColim u ∧ S (Y.ob 0)

variable [Stable D] {j : Enh R D}

lemma fits_iff (s : D.triCat.Stable S) (c : ScriptCone P j) (x : (Scripts P).Obj) :
    restrict P j S x.val ↔ S (c.apex.h.obj x) := by
  unfold restrict
  rw [← perform_ob]
  refine ⟨?_,fun h => ⟨x.2,_,_,c.colim x,h⟩⟩
  rintro ⟨_,Y,_,k,h⟩
  obtain ⟨a,_⟩ := k.uniq (c.colim x)
  exact s.via_iso (isoV a 0) h

variable {Q : Diag seq R → Prop}

lemma scripts_ext {x y : (Scripts P).Obj} (e : x.val = y.val) : x = y := by
  cases x
  cases y
  cases e
  rfl

lemma lift_scripts (sub : Q ≤ P) :
    ∃ k : Enh (Scripts Q) (Scripts P), (inputs P).enh.comp k = (inputs Q).enh ∧ k.h.Full ∧
      ∀ x, (k.h.obj x).val = x.val := by
  obtain ⟨k,e⟩ := factor P (inputs Q).enh (fun x => sub x.1 x.2)
  have h := congrArg DGCat.Obj.h e
  rw [DGCat.Obj.comp_h, Strict.enh_h, Strict.enh_h] at h
  have := ((seq ⤇ R).ι_qff P).faithful
  have : (k.h ⋙ (inputs P).h).Full := by rw [h]; exact ((seq ⤇ R).ι_qff Q).full
  exact ⟨k,e,Functor.Full.of_comp_faithful _ (inputs P).h,fun x =>
    congrArg (fun f => f.obj x) h⟩

variable [Stable R]

lemma stable_restrict (s : D.triCat.Stable S) (h : Presents P j) :
    (seq ⤇ R).triCat.Stable (restrict P j S) := by
  have : Stable (Scripts P) := (seq ⤇ R).stable_full h.stable
  have := ((seq ⤇ R).ι_qff P).full
  have := ((seq ⤇ R).ι_qff P).faithful
  obtain ⟨c,_⟩ := h.cone
  exact stable_smaller (inputs P).exact h.stable (fun x hx => ⟨⟨x,hx⟩,rfl⟩)
    ((s.comap c.apex.exact).congr (fun x => (fits_iff s c x).symm)) (fun _ a => a.1)

omit [Stable R] in
lemma ScriptCone.restrict_target (s : D.triCat.Stable S) (c : ScriptCone Q j)
    (h : Q ≤ restrict Q j S)
    (F : Enh R (D.full S)) (e : (D.ι S).enh.comp F = j) :
    (∃ b : ScriptCone Q F, (D.ι S).enh.comp b.apex = c.apex) ∧ Realizes Q F (D.ι S).enh := by
  have a (x : (Scripts Q).Obj) : S ((c.Y.ob x).ob 0) := (fits_iff s c x).mp (h x.1 x.2)
  obtain ⟨Y,ey⟩ := factor_pair S c.Y (fun x i => by
    have := (c.colim x).isConst.go (Nat.zero_le i)
    exact s.via_iso (asIso ((c.Y.ob x).go (Nat.zero_le i))) (a x))
  subst j
  exact c.pull_target (D.ι_qff S) Y (by rw [Strict.enh_post, Strict.enh_comp, ey])

theorem Presents.on_sub (p : Presents P j) (s : D.triCat.Stable S)
    (F : Enh R (D.full S)) (e : (D.ι S).enh.comp F = j) :
    Presents (restrict P j S) F ∧ Realizes (restrict P j S) F (D.ι S).enh := by
  have inside (x : R.Obj) : S (j.ob x) := by rw [← e]; exact (F.ob x).2
  let Q := restrict P j S
  obtain ⟨k,g,kfull,kv⟩ := lift_scripts (show Q ≤ P from fun _ h => h.1)
  obtain ⟨c,r,t⟩ := p.cone
  obtain ⟨d,h⟩ := c.pull_perform k j (by unfold perform; rw [DGCat.Obj.comp_assoc, g])
  obtain ⟨⟨b,hb⟩,z⟩ := d.restrict_target s (fun _ a => ⟨a,a.2⟩) F e
  change Presents Q F ∧ Realizes Q F _
  refine ⟨⟨stable_restrict s p,?_,⟨b,?_⟩⟩,z⟩
  · intro n X hx
    obtain ⟨_,_,m⟩ := (hx.comp j).cocone
    exact ⟨p.stops n X hx,_,_,m,inside _⟩
  · have sq := congrArg DGCat.Obj.h (hb.trans h)
    rw [DGCat.Obj.comp_h, DGCat.Obj.comp_h, Strict.enh_h] at sq
    have := (D.ι_qff S).full
    have := (D.ι_qff S).faithful
    refine roofs_sub _ _ k.h _ r t sq ?_
    rintro x y ⟨u⟩
    exact ⟨⟨x.val,(fits_iff s c x).mpr (s.via_iso u.symm y.2)⟩,(by apply scripts_ext; exact kv _)⟩

end OAI.NumberTheory.Langlands.DG.seq
