module

public import OAI.NumberTheory.Langlands.DG.SeqExhaust

/-!
# Testing realizers by Fubini

Let c be a cone for j and w : E → const x an exhaustion of a script x.
The double sequence E has stopped rows and columns converging trivially to x.
Thus G sends c.u(x) to a colimit iff G c.apex sends w to a colimit, by Fubini:
on the rows c.u is a colimit even after G since they are stopped.
Also c.apex sends w to a colimit by Fubini.

Given another cone d, suppose its apex is identified with G c.apex. Thus G
realizes all scripts. This is used for the extension theorem, once factoring the
apex through a localization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.seq

open CategoryTheory Limits

variable {A R D T : DGCat.{0}} {P : Diag seq R → Prop}

section

variable [Stable D] {E : Diag seq A} {x : A.Obj} {w : E ⟶ const x}

lemma send_double {F : Enh A (seq ⤇ D)}
    (h : ∀ m i : ℕ, m ≤ i → IsIso (atV (F.h.map (atV w i)) m)) :
    Send F w := by
  have c := (isConst_const x).comp F
  apply isColim_pointwise
  intro m
  refine isColim_of_tail (c.post (vert D m)) ⟨m,fun i hi => ?_⟩
  rw [atV_post, atV_post_enh]
  exact h m i hi

section
variable {B C : DGCat.{0}} {K : Shape} {F G : Enh B C}

@[instance_reducible]
def PreOn (X : Diag K B) (u : F ⟶ G) :
    (F.post K).h.obj X ⟶ (G.post K).h.obj X :=
  (X.pre C).h.map u

lemma PreOn_atV (P : ∀ {s t : C.Obj}, (s ⟶ t) → Prop)
    (X : Diag K B) (u : F ⟶ G) (i : K.Obj) :
    P (atV (PreOn X u) i) ↔ P (atV u (X.ob i)) :=
  iff_of_eq (congrArg P (atV_pre X u i))

lemma PreOn_sq (u : F ⟶ G) {X Y : Diag K B} (v : X ⟶ Y) :
    PreOn X u ≫ (G.post K).h.map v = (F.post K).h.map v ≫ PreOn Y u :=
  (interchange u v).symm

end

lemma send_fubini {F Y : Enh A (seq ⤇ D)} (u : F ⟶ Y) (hy : IsConst (Y.ob x))
    (h : Send F w) (hu : ∀ i, IsColim (atV u (E.ob i))) :
    Send ((vertZero D).enh.comp Y) w ↔ IsColim (atV u x) := by
  have z := (isConst_const x).comp Y
  rw [send_comp]
  unfold Send
  rw [Strict.enh_post, Strict.enh_h]
  exact (fubini (PreOn_sq u w) (fun i => (PreOn_atV IsColim E u i).mpr (hu i))
    h z (fun _ => hy)).trans (PreOn_atV IsColim (const x) u (0:ℕ))

omit [Stable D] in
lemma send_post [Stable T] {F Y : Enh A (seq ⤇ D)} (u : F ⟶ Y)
    (hy : IsConst (Y.ob x)) (G : Enh D T)
    (h : Send ((G.post seq).comp F) w)
    (hu : ∀ i, Send G (atV u (E.ob i))) :
    Send (G.comp ((vertZero D).enh.comp Y)) w ↔ Send G (atV u x) := by
  rw [← DGCat.Obj.comp_assoc, ← vertZero_post, DGCat.Obj.comp_assoc]
  exact (send_fubini (preAct u (G.post seq)) (hy.comp G) h
    (fun i => (atV_preAct IsColim u (G.post seq) _).mpr (hu i))).trans
    (atV_preAct IsColim u (G.post seq) x)

end

variable {x : (Scripts P).Obj} {E : Diag seq (Scripts P)} {w : E ⟶ const x}

lemma Exhausts.send_perform [Stable D] (hw : Exhausts w) (j : Enh R D) :
    Send (perform P j) w := by
  apply send_double
  unfold perform
  rw [DGCat.Obj.comp_h, Strict.enh_h]
  intro m i hi
  change IsIso (atV ((j.post seq).h.map ((inputs P).h.map (atV w i))) m)
  rw [atV_post_enh]
  have := hw.2 i m hi
  exact j.h.map_isIso _

variable [Stable D] {j : Enh R D}

lemma Exhausts.send (hw : Exhausts w) (c : ScriptCone P j) :
    Send c.apex w :=
  (send_fubini c.u (c.colim x).isConst (hw.send_perform j)
    (fun _ => c.colim _)).mpr (c.colim x)

variable [Stable T]

lemma Exhausts.send_comp (hw : Exhausts w) (c : ScriptCone P j) (G : Enh D T) :
    Send (G.comp c.apex) w ↔ Send G (atV c.u x) := by
  apply send_post _ (c.colim _).isConst G
  · unfold perform
    rw [← DGCat.Obj.comp_assoc, ← DGCat.Obj.comp_post]
    exact hw.send_perform (G.comp j)
  · intro i
    have s : Stops i ((perform P j).ob (E.ob i)) := (hw.1 i).comp j
    exact (c.colim _).send_stops s G

variable [Stable R] {F : Enh R T}

/-- Factoring the two apex functors gives an extension realizing the scripts. -/
theorem ScriptCone.extends_of_descends (hp : ∀ n X, Stops n X → P X)
    (c : ScriptCone P j) (d : ScriptCone P F)
    (G : Enh D T) (e : G.comp c.apex ≅ d.apex) :
    Realizes P j G ∧ Nonempty (G.comp j ≅ F) := by
  constructor
  · let Good (Z : Diag seq D) := ∀ Y (v : Z ⟶ Y), IsColim v → Send G v
    have k (x : (Scripts P).Obj) : Good (j.comp x.1) := by
      obtain ⟨E,w,hw⟩ := exhaustion hp x
      have h := (hw.send_comp c G).mp ((hw.send d).iso e.symm)
      rw [← perform_ob]
      exact fun _ _ hv => h.other (c.colim x) hv
    intro X h
    change Good (j.comp X)
    exact k ⟨X,h⟩
  · obtain ⟨a⟩ := enter_exists hp
    have b : Nonempty (G.comp (c.apex.comp a.raw) ≅ F) := by
      rw [← DGCat.Obj.comp_assoc]
      exact ⟨(a.raw.pre T).h.mapIso e ≪≫ (d.enter a).some⟩
    exact ⟨(G.post R.bar).h.mapIso (c.enter a).some.symm ≪≫ b.some⟩

end OAI.NumberTheory.Langlands.DG.seq
