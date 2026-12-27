module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GraftRow

/-!
# Echo descent through batches
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory P2 Log SharedCat

namespace Rig

section
variable {C E : Type*} [Category* C] [Category* E] {p : C ⥤ E} {t : E ⥤ C}
    {a : BatchAdj p t}
    {P Q : Type*} [Category* P] [Category* Q] {F : P ⥤ C} {G : Q ⥤ E}
    {x y z : C} {s : E}
    {u : Rig F x} {v : Rig F y} {U : Rig G (p.obj x)} {V : Rig G (p.obj y)}
    {W : Rig G s} {i : s ⟶ p.obj x}

/-- A cover allows us to lift through a not-yet-rigged row when
each piece lifts. -/
lemma Cover.onto (h : Cover a W U i)
    (r : Resums a u v U V)
    {f : x ⟶ z} {q : y ⟶ z}
    {l} (hl : W.Lift V l) (e : l ≫ p.map q = i ≫ p.map f) :
    ∃ k, u.Lift v k ∧ k ≫ q = f := by
  obtain ⟨_,hk,ek⟩ := h.section_
  exact ⟨_,r _ (hk.comp hl),by rw [a.sum_post,Category.assoc,e,← Category.assoc,
    ← a.sum_post, ek,Category.id_comp]⟩

lemma Cover.lse (h : Cover a W U i)
    (r : Resums a u v U V) (r' : Resums a v u V U)
    {f : x ⟶ y}
    (k : Cover a W V (i ≫ p.map f)) :
    u.LSE v f :=
  ⟨h.test r k.lift, k.onto r' h.lift (by simp)⟩

end

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    {F : A ⥤ C} {G : B ⥤ D} {p : A ⥤ B} {q : C ⥤ D}
    {x y : C} {u : Rig F x} {v : Rig F y} {i : x ⟶ y}

lemma LSE.targets {w : Rig F y} (h : u.LSE v i) (k : u.LSE w i) :
    v.Same w :=
  ⟨h.lift_of_comp (by simpa using k.lift), k.lift_of_comp (by simpa using h.lift)⟩

lemma LSM.begins {w : Rig F x} (h : u.LSM v i) (k : w.LSM v i) :
    u.Same w :=
  ⟨k.lift_of_comp (by simpa using h.lift), h.lift_of_comp (by simpa using k.lift)⟩

lemma LIso.push_same (s : p ⋙ G ≅ F ⋙ q) {w : Rig F x} (h : u.Same w) :
    (u.push s).Same (w.push s) := by
  have := h.push s; rwa [Functor.mapIso_refl] at this

variable {s : p ⋙ G ≅ F ⋙ q} (d : Down s)
include d

lemma Down.lesser {U : Rig G (q.obj x)}
    (hi : IsSplitMono i) (h : U.LSM (v.push s) (q.map i)) :
    ∃ u : Rig F x, (u.push s).Same U :=
  let ⟨_, k,e⟩ := h.exists_ret
  let ⟨u,g,_hg,eg⟩ := d.mono hi (k.comp h.lift) e
  have t : u.LSM v i := eg ▸ u.lsm_ap v g
  ⟨u,(t.push s).begins h⟩

lemma Down.fewer {V : Rig G (q.obj y)}
    (hi : IsSplitEpi i) (h : (u.push s).LSE V (q.map i)) :
    ∃ v : Rig F y, (v.push s).Same V :=
  let ⟨_,k,e⟩ := h.exists_sec
  let ⟨v,g,_hg,eg⟩ := d.epi hi (h.lift.comp k) e
  have t : u.LSE v i := eg ▸ u.lse_ap v g
  ⟨v,(t.push s).targets h⟩

lemma Down.same {w : Rig F x} (h : (u.push s).Same (w.push s)) : u.Same w :=
  ⟨d.desc (by simpa using h.hom), d.desc (by simpa using h.inv)⟩

end Rig

namespace Dawn
universe u v

variable {α I : Type} {R : Realization} {H : Horizon.{u,v} R}
    (X : Dawn H) (b : Budget α) (B : α → AxBlock ℝ I)

lemma echo_faithful : (X.echo b B).Faithful := Liminal.faithful _ _ _ X.measures

lemma down : Rig.Down (X.sill b B) :=
  Liminal.down _ _ _ X.measures X.faithful X.complete fun _ => X.closed _

lemma reflects : ReflectsGInv (X.echo b B) :=
  Liminal.reflects _ _ _ X.measures X.complete fun _ => X.closed _

variable {X b B}

abbrev chime {x} (u : Rig (X.sense b B) x) := u.push (X.sill b B)

abbrev replay {x} (u : Rig (X.sense b B) x) {γ : Type} (q : γ → α) :=
  u.push (X.pullSense b B q .rfl)

lemma chime_pull {x} (u : Rig (X.sense b B) x) {γ : Type} (q : γ → α) :
    ((chime u).push (X.mate b B q)).Same (chime (replay u q)) :=
  Liminal.mate_square q u

variable {β : α → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (he : b.ExpBatch β) {x}
    (w : Rig (X.sense (b.comp (Sigma.fst (β := β))) (B ∘ Sigma.fst)) x)
    {y} {f : x ⟶ (SensorPi.pull Sigma.fst).obj y}

def weft : Rig (X.sense b B) ((SensorPi.total β).obj x) :=
  w.push (X.sys.senseAdj (L := X.plot) (S' := X.palette B) he.batch).totalIso

lemma cover_weft :
    Rig.Cover (SensorPi.adj β) w (replay (weft he w) Sigma.fst) ((SensorPi.adj β).incl x) :=
  without_expected_type (Rig.spans (X.sys.senseAdj (L := X.plot) (S' := X.palette B) he.batch) w).cover

variable {w}

omit [∀ i, DecidableEq (β i)] in
lemma cover_chime {u : Rig (X.sense b B) y}
    (h : Rig.Cover (SensorPi.adj β) w (replay u Sigma.fst) f) :
    Rig.Cover (H.adj he) (x := (H.size.echo b).obj y)
      (chime w) ((chime u).push (X.mate b B Sigma.fst))
      (without_expected_type (H.size.echo (b.comp Sigma.fst)).map f) := by
  refine Rig.Cover.replace ?_ (Rig.lIso_refl _) (chime_pull u Sigma.fst).symm
  obtain ⟨k,l,e⟩ := h.section_
  refine ⟨h.lift.push _,_,l.push _,?_⟩
  have t := H.echo_sum he (k ≫ f)
  rw [e, CategoryTheory.Functor.map_id] at t
  erw [Functor.map_comp] at t
  exact t.symm

variable {v : Rig (X.hear b B) ((H.size.echo b).obj y)}
    (h : Rig.Cover (H.adj he) (x := (H.size.echo b).obj y)
      (chime w) (v.push (X.mate b B Sigma.fst))
      (without_expected_type (H.size.echo (b.comp Sigma.fst)).map f))

include h

lemma weft_lse :
    (chime (weft he w)).LSE v ((H.size.echo b).map ((SensorPi.adj β).desc f)) := by
  refine (cover_chime he (cover_weft he w)).lse
    (Liminal.resums he (chime (weft he w)) v)
    (Liminal.resums he v (chime (weft he w))) ?_
  erw [Liminal.under_echo (F := X.sys) Sigma.fst ((SensorPi.adj β).desc f), ← Functor.map_comp, BatchAdj.incl_desc]
  exact h

lemma descend_weft (hf : IsSplitEpi ((SensorPi.adj β).desc f)) :
    ∃ u, (chime u).Same v :=
  (X.down b B).fewer hf (weft_lse he h)

lemma cover_of_chime {u : Rig (X.sense b B) y} (hu : (chime u).Same v) :
    Rig.Cover (SensorPi.adj β) w (replay u Sigma.fst) f := by
  have := X.echo_faithful b B
  have l : (weft he w).LSE u ((SensorPi.adj β).desc f) :=
    (X.down b B).lse (X.reflects b B)
      ((weft_lse he h).replace (Rig.lIso_refl _) hu.symm)
  obtain ⟨g,k,e⟩ := l.exists_sec
  have t := (cover_weft he w).post (V := replay u Sigma.fst) (l.lift.push _) (k.push _) e
  rwa [BatchAdj.incl_desc] at t

end Dawn
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
