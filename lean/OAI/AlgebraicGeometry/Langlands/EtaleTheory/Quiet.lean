module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Exact
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Journey

/-!
# Uniform monodromy control on a stratum

A family of lisse ℓ-power torsion sheaves is controlled here if all
loops sufficiently near identity (at each base point) have ℓ-power
order on each member. Thus exact-sequence properties are easy to check,
also for any specific system of loop neighborhoods. The condition is
stable under all pullbacks.

This intrinsic description also allows testing the entire family
against a *single* permutation packet on a connected base.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false
open CategoryTheory Site Filter Topology

variable {S : Site} {X Y : Spc}

/-- Loop neighborhoods, to be used to record possible wildness in
the group-theoretic sense (not referring to inertia at the boundary). -/
abbrev Beat (S : Site) (X : Spc) := ∀ p : S.Pt X, {A : Set (Loop p) // A ∈ 𝓝 1}

def Beat.meet (b c : Beat S X) : Beat S X :=
  fun p => ⟨_,inter_mem (b p).property (c p).property⟩

def Beat.all (S : Site) (X : Spc) : Beat S X :=
  fun _ => ⟨_,univ_mem⟩

def Beat.pull (b : Beat S X) (u : Y ⟶ X) : Beat S Y :=
  fun p => ⟨Loop.pushHom p u ⁻¹' (b (p.map u)).val,
    (Journey.continuous_push u).continuousAt (b _).property⟩

namespace Sh

structure Quiet (ℓ : ℕ) (b : Beat S X) (F : Sh S X) : Prop where
  lisse : F.FinLisse
  tors : ∃ n : ℕ, ∀ p (x : F.pt p), (ℓ^n) • x = 0
  small (p) : ∀ a ∈ (b p).val, ∃ n : ℕ, ∀ x, (a ^ (ℓ^n)).map lisse x = x

variable {ℓ : ℕ} {b : Beat S X} {F G H : Sh S X}

lemma Quiet.pull (h : F.Quiet ℓ b) (u : Y ⟶ X) :
    (F.pull u).Quiet ℓ (b.pull u) := by
  obtain ⟨n,hn⟩ := h.tors
  refine ⟨h.lisse.pull u,⟨n,fun _ _ => hn _ _⟩,fun p a ha => ?_⟩
  obtain ⟨m,e⟩ := h.small (p.map u) (Loop.pushHom p u a) ha
  rw [← map_pow] at e
  exact ⟨m,e⟩

lemma Quiet.mono {c : Beat S X} (h : F.Quiet ℓ b) (e : ∀ p, (c p).val ⊆ (b p).val) :
    F.Quiet ℓ c :=
  ⟨h.lisse,h.tors,fun p _ ha => h.small p _ (e p ha)⟩

lemma FinLisse.quiet (h : F.FinLisse) (k : ∃ n : ℕ, ∀ p (x : F.pt p), (ℓ^n) • x = 0) :
    ∃ b, F.Quiet ℓ b :=
  ⟨fun p => ⟨_,(1 : Loop p).locally_map h⟩,h,k,fun p a ha => ⟨0,fun x => by
    change a.map h = _ at ha
    rw [pow_zero, pow_one, ha]; rfl⟩⟩

lemma Quiet.sub (q : G.Quiet ℓ b) (f : F.Hom G) (hf : f.Injective) (l : F.FinLisse) :
    F.Quiet ℓ b := by
  obtain ⟨n,hn⟩ := q.tors
  refine ⟨l,⟨n,fun p x => hf p (by rw [map_nsmul,hn,map_zero])⟩,fun p a ha => ?_⟩
  obtain ⟨m,e⟩ := q.small p a ha
  exact ⟨m,fun x => hf p (by rw [← Journey.natural _ l q.lisse,e])⟩

lemma Quiet.quotient (q : F.Quiet ℓ b) (f : F.Hom G) (hf : f.Surjective) (l : G.FinLisse) :
    G.Quiet ℓ b := by
  obtain ⟨n,hn⟩ := q.tors
  refine ⟨l,⟨n,fun p y => ?_⟩,fun p a ha => ?_⟩
  · obtain ⟨x,rfl⟩ := hf p y
    rw [← map_nsmul, hn, map_zero]
  · obtain ⟨m,e⟩ := q.small p a ha
    refine ⟨m,fun y => ?_⟩
    obtain ⟨x,rfl⟩ := hf p y
    rw [Journey.natural _ q.lisse,e]

lemma fixed_pow {p : S.Pt X} {a : Loop p} {l : F.FinLisse} (h : ∀ x, a.map l x = x)
    (k : ℕ) (x) : (a ^ k).map l x = x := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih => rw [pow_succ', Journey.mul_map, AddEquiv.trans_apply, h, ih]

lemma SES.quiet {f : F.Hom G} {g : G.Hom H} (e : SES f g)
    (h : F.Quiet ℓ b) (t : H.Quiet ℓ b) : G.Quiet ℓ b := by
  obtain ⟨r,hr⟩ := h.tors
  obtain ⟨s,hs⟩ := t.tors
  have l := e.lisse h.lisse t.lisse
  refine ⟨l,⟨r+s,fun p x => ?_⟩,fun p a ha => ?_⟩
  · obtain ⟨y,hy⟩ := ((e p).exact (ℓ^s • x)).mp (by rw [map_nsmul, hs])
    rw [pow_add,mul_smul,← hy,← map_nsmul,hr,map_zero]
  · obtain ⟨m,u⟩ := h.small p a ha
    obtain ⟨n,v⟩ := t.small p a ha
    let c := a ^ (ℓ^(m+n))
    refine ⟨m+n+r,fun x => ?_⟩
    obtain ⟨y,hy⟩ := ((e p).exact (c.map l x - x)).mp (by
      rw [map_sub,← c.natural l t.lisse]
      unfold c
      rw [pow_add, pow_mul', fixed_pow v, sub_self])
    have step (k : ℕ) : (c^k).map l x = f.pt p (k • y) + x := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ',Journey.mul_map,AddEquiv.trans_apply,ih,map_add,
          c.natural h.lisse,add_smul,one_smul,map_add,hy]
        unfold c
        rw [pow_add,pow_mul, fixed_pow u,add_assoc,sub_add_cancel]
    rw [pow_add,pow_mul,step,hr,map_zero,zero_add]

lemma Quiet.retract (h : G.Quiet ℓ b) (f : F.Hom G) (g : G.Hom F)
    (e : g.comp f = F.id) : F.Quiet ℓ b := by
  have a (p) : Function.LeftInverse (g.pt p) (f.pt p) :=
    fun x => congrArg (fun t : F.Hom F => t.pt p x) e
  exact h.sub f (fun p => (a p).injective) (finLisse_image h.lisse h.lisse g f
    (fun p => (a p).surjective) (fun p => (a p).injective))

lemma quiet_zero (h : ∀ p, Subsingleton (F.pt p)) : F.Quiet ℓ b := by
  have l : F.FinLisse := by
    let : ∀ p, Unique (F.pt p) := fun _ => ⟨⟨0⟩,fun _ => Subsingleton.elim ..⟩
    exact ⟨fun _ => inferInstance,fun _ => Eventually.of_forall fun _ => by simp [mass],
      fun _ _ _ _ _ ne => (ne (Subsingleton.elim ..)).elim⟩
  exact ⟨l,⟨0,fun _ _ => Subsingleton.elim ..⟩,fun _ _ _ => ⟨0,fun _ => Subsingleton.elim ..⟩⟩

lemma quiet_bijective (f : F.Hom G) (hf : f.Bijective) : F.Quiet ℓ b ↔ G.Quiet ℓ b :=
  ⟨fun h => h.quotient f (fun p => (hf p).2) ((finLisse_bijective _ hf).mp h.lisse),
   fun h => h.sub f (fun p => (hf p).1) (h.lisse.of_bijective f hf)⟩

variable {I : Type*}

def Formation (ℓ : ℕ) (F : I → Sh S X) : Prop :=
  ∃ b, ∀ i, (F i).Quiet ℓ b

lemma Formation.pull {F : I → Sh S X} (h : Formation ℓ F) (u : Y ⟶ X) :
    Formation ℓ (fun i => (F i).pull u) := by
  obtain ⟨_,h⟩ := h
  exact ⟨_,fun i => (h i).pull u⟩

lemma Formation.finite [Finite I] {F : I → Sh S X}
    (h : ∀ i, ∃ b, (F i).Quiet ℓ b) : Formation ℓ F := by
  choose b hb using h
  exact ⟨fun p => ⟨_,iInter_mem.mpr fun i => (b i p).property⟩,
    fun i => (hb i).mono fun _ => Set.iInter_subset _ i⟩

end Sh
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
