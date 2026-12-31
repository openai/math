module

public import OAI.NumberTheory.Langlands.DG.Sample.Patch

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Sample

open CategoryTheory Vec

variable {T : Type*}


variable {A B C : T → vec.Obj} {P : Patch A} {Q : Patch B} {R : Patch C}

namespace Patch

def leg (P : Patch A) (t) : vec.Z P.X (A t) := cycle (P.p t)

def Works (P : Patch A) (Q : Patch B) (f : vec.hom P.X Q.X)
    (g : ∀ t, vec.hom (A t) (B t)) : Prop :=
  ∀ t, vec.comp (Q.leg t).1 f = vec.comp (g t) (P.leg t).1

namespace Works

variable {f f' : vec.hom P.X Q.X} {g g' : ∀ t, vec.hom (A t) (B t)}

theorem zero (P : Patch A) (Q : Patch B) : P.Works Q 0 (fun _ => 0) :=
  fun _ => by rw [map_zero,map_zero];rfl

theorem sub (a : P.Works Q f g) (b : P.Works Q f' g') :
    P.Works Q (f-f') (fun t => g t - g' t) :=
  fun t => by rw [map_sub,a t,b t,map_sub];rfl

theorem add (a : P.Works Q f g) (b : P.Works Q f' g') :
    P.Works Q (f+f') (fun t => g t + g' t) :=
  fun t => by rw [map_add,a t,b t,map_add];rfl

theorem smul (a : P.Works Q f g) (q : ℚ) :
    P.Works Q (q • f) (fun t => q • g t) :=
  fun t => by rw [map_smul,a t,map_smul];rfl

theorem id (P : Patch A) : P.Works P (vec.id _) (fun _ => vec.id _) :=
  fun _ => by rw [vec.comp_id,vec.id_comp]

theorem comp {h k} (b : Q.Works R h k) (a : P.Works Q f g) :
    P.Works R (vec.comp h f) (fun t => vec.comp (k t) (g t)) :=
  fun t => by rw [← vec.assoc,b t,vec.assoc,a t,vec.assoc]

theorem d (a : P.Works Q f g) {n} (h : ∀ t, Deg n (g t)) :
    P.Works Q ((vec.hom _ _).d f) (fun t => (vec.hom _ _).d (g t)) := by
  intro t
  have z := congrArg (vec.hom _ _).d (a t)
  rw [vec.d_comp _ (Q.leg t).2.1,vec.d_comp _ (h t),
      (Q.leg t).2.2,(P.leg t).2.2] at z
  simpa using z

theorem act (a : P.Works Q f g) (t) (x) :
    Q.p t (Vec.act f x) = Vec.act (g t) (P.p t x) :=
  congrArg (fun k => Vec.act k x) (a t)

theorem deg (a : P.Works Q f g) {n} (h : ∀ t, Deg n (g t)) : Deg n f := by
  apply Vec.act_deg.mpr
  intro m x dx
  exact Q.deg (fun t => by rw [a.act]; exact Vec.act_deg.mp (h t) ((P.p t).deg dx))

theorem eq (a : P.Works Q f g) (b : P.Works Q f' g') (h : ∀ t, g t = g' t) : f = f' :=
  Vec.ext (fun x => Q.ext (fun t => by rw [a.act,b.act,h]))

end Works

theorem Spans.lift {S : Type} {b : S → ∀ t, A t} (s : P.Spans b)
    (g : ∀ t, vec.hom (A t) (B t)) {n} (h : ∀ t, Deg n (g t))
    (maps : ∀ i, Q.Has (fun t => act (g t) (b i t))) :
    ∃ f, P.Works Q f g := by
  have maps' : ∀ a, Q.Has (fun t => act (g t) (P.p t a)) := by
    refine s.ind (fun x => Q.Has (fun t => act (g t) (x t))) ?_ ?_ ?_ maps
    · simpa using Q.has_zero
    · intro _ _ hx hy
      simp only [Pi.add_apply,map_add]
      exact hx.add hy
    · intro q _ hx
      simp only [Pi.smul_apply,map_smul]
      exact hx.smul q
  obtain ⟨f,e⟩ := represent (fun t => (Q.p t).val) Q.ext
    (fun t => act (g t) ∘ₗ (P.p t).val) maps'
  have d : OfDeg n f :=
    fun {_ _} dx => Q.deg (fun t => by rw [e]; exact act_deg.mp (h t) ((P.p t).deg dx))
  exact ⟨Vec.lift f n d,fun t => Vec.ext (e t)⟩

end Patch

end Sample
end OAI.NumberTheory.Langlands.DG
