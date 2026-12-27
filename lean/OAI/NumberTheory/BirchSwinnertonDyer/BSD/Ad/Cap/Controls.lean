module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cap.Axon

/-! Compensating moves on GHZ taps. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Flat H H.Row _root_.Filter Filter Topology
open scoped Classical


open scoped _root_.Matrix
open Long
namespace Cap

open scoped Kronecker
open Fan Mat CAT

section
variable {I J : Type} [Fintype I] {m : Matrix I I ℂ}

/-- A label-level matrix acting entirely at one place. Rack profile
matches a residual layout (unchanged) times this place. -/
theorem atPlace (S : Rack J) (f : I → J) (p : Base) {R : Rack I}
    (sub : R.Sub (S.prod (.leg p I)) (fun i => (f i,i)))
    (h : ∀ i j, f i ≠ f j → m i j = 0) :
    R.Pass R m m.opNorm := by
  let T := S.prod (.leg p I)
  let U : Rack I := ⟨T.box, Function.Embedding.trans
    ⟨fun i => (f i,i),fun _ _ e => congrArg Prod.snd e⟩ T.code⟩
  have move {X Y : Rack I} (e : X.Sub Y id) : X.Pass Y 1 1 :=
    .of_sub e (by simp [Matrix.one_apply])
  have e : R.Sub U id := sub
  suffices U.Pass U m m.opNorm by
    simpa using ((move e).mul this).mul (move (X:=U) (Y:=R) (fun _ _ _ => (e ..).symm))
  obtain ⟨k,hk,g⟩ := (Rack.Pass.one S).kron (.at_point
    (Rack.leg_on I (Finset.mem_singleton_self p)) (Rack.leg_on I (Finset.mem_singleton_self p)) m)
  refine ⟨k,Rack.lifts_iff.mpr ⟨?_,?_⟩,by simpa using g⟩
  · intro i j
    change k.matrix (T.code (f i,i)) (T.code (f j,j)) = _
    unfold T; rw [hk.code,Matrix.kroneckerMap_apply]
    by_cases he : f i = f j
    · simp [Matrix.one_apply,he]
    · simp [h i j he]
  · intro i b hb
    change k.matrix (T.code (f i,i)) b ≠ 0 at hb
    obtain ⟨⟨a,j⟩,rfl⟩ := (Rack.lifts_iff.mp hk).2 _ b hb
    unfold T at hb
    rw [hk.code] at hb
    simp [Matrix.one_apply] at hb
    have hi : f i = f j := of_not_not (mt (h _ _) hb.2)
    rw [← hb.1,hi]
    exact ⟨j,rfl⟩

end

variable {a : Ambient} {A B C : Slot}

structure Stamp (a : Ambient) (A : Slot) where
  lay : a.Sheet A
  z : ℕ → ℂ
  nz : ∀ i, z i ≠ 0

namespace Stamp

variable (X : Stamp a A) (Y : Stamp a B)

@[instance_reducible] def gen : a.env.Gen A where
  col := A
  lay := X.lay
  row := X.z • 1
  full := ⟨X.z⁻¹ • 1, by
    rw [smul_mm,one_mm,smul_smul,show X.z * X.z⁻¹ = 1 from
      funext fun _ => mul_inv_cancel₀ (X.nz _),one_smul]⟩

def prog := a.env.gen X.gen

@[instance_reducible] def ten : Stamp a (A*B) :=
  ⟨X.lay.prod Y.lay,X.z*Y.z,fun _ => mul_ne_zero (X.nz _) (Y.nz _)⟩

@[instance_reducible] def perm (σ : Reindex A B) : Stamp a B :=
  ⟨⟨fun i => ⟨_,(σ i).symm.toEmbedding.trans (X.lay.rack i).code⟩,
    X.lay.near⟩,X.z,X.nz⟩

theorem prog_ten : (X ⊗ₛ Y).prog = X.prog.ten Y.prog := by
  simp [prog, Program.ten_gen, gen, Layers.Gen.ten, ten, smul_kron,kron_smul,smul_smul,mul_comm Y.z X.z]
  rfl

theorem carry (g : BasisChange B A)
    (l : a.layers.Link X.lay Y.lay g.inv)
    (r : a.layers.Link Y.lay X.lay g.mat)
    (e : X.z = Y.z) :
    X.prog.push g.mat = Y.prog := by
  rw [prog,prog,Env.push_gen _ _ g.surj,le_antisymm_iff,
    Env.gen_le,Env.gen_le,Layers.Gen.below_iff,Layers.Gen.below_iff]
  exact ⟨⟨_,r,by simp [gen,Layers.Gen.push,mm_smul,smul_mm,e]⟩,
    ⟨_,l,by simp [gen,Layers.Gen.push,mm_smul,smul_mm,e]⟩⟩

theorem slide (σ : Reindex A B) (h : ∀ i, (X.lay.rack i).Sub (Y.lay.rack i) (σ i))
    (e : X.z = Y.z) :
    X.prog.push (σ.mat ℂ) = Y.prog :=
  X.carry Y (.perm σ) (Place.Sheet.tie h).1 (Place.Sheet.tie h).2 e

theorem prog_perm (σ : Reindex A B) :
    (σ ◂ₛ X).prog = X.prog.push (σ.mat ℂ) := by
  symm
  refine X.slide _ σ (fun i p j k => ?_) rfl
  simp [perm, Rack.same]

theorem single (p : ℕ → Base) (S : ∀ i, Rack (B i)) (f : ∀ i, A i → B i)
    (h : ∀ i, (X.lay.rack i).Sub ((S i).prod (.leg (p i) (A i))) (fun j => (f i j,j)))
    (g : BasisChange A A) (hg : g.Unitary)
    (hd : ∀ i j k, f i j ≠ f i k → g.mat i j k = 0) :
    X.prog.push g.mat = X.prog := by
  have r (u : BasisChange A A) (hu : u.Unitary)
      (d : ∀ i j k, f i j ≠ f i k → u.mat i j k = 0) :
      a.layers.Link X.lay X.lay u.mat :=
    Place.Sheet.Simple.link (.contraction fun i =>
      (atPlace _ _ _ (h i) (d i)).mono (norm_le_of_iso (by rw [hu.adj_mat,u.im]) i))
  refine X.carry X g (r _ hg.symm ?_) (r _ hg hd) rfl
  intro i j k hk; rw [BasisChange.symm_mat,← hg.adj_mat]; simp [hd i k j (Ne.symm hk)]

end Stamp

@[instance_reducible] def ticket (a : Ambient) (A : Slot) (F : Fan) : Stamp a A :=
  ⟨F.sheet a.toPlace A,F.scalar A,F.scalar_ne_zero A⟩

@[simp] theorem ticket_same (a : Ambient) (A : Slot) (F : Fan) (i p j k) :
    ((ticket a A F).lay.rack i).same p j k ↔ (p ∈ F.edge 0 (a.lam i) → j = k) :=
  same_rack ..

@[simp] theorem Stamp.ten_same (X : Stamp a A) (Y : Stamp a B) (i p j k) :
    ((X ⊗ₛ Y).lay.rack i).same p j k ↔
      (X.lay.rack i).same p j.1 k.1 ∧ (Y.lay.rack i).same p j.2 k.2 := Iff.rfl

variable [Live A] [Live B]

theorem rep_ticket (ha : a.Rated A) (F) :
    (cap ha F).Rep (ticket a A F).prog := rep_cap ha F

theorem ten_cap (ha : a.Rated A) (hb : a.Rated B) (F) :
    cap ha F ⊗ₛ cap hb F = cap (ha.mul hb) F := by
  apply ((rep_ticket ha F).ten (rep_ticket hb F)).unique
  rw [← Stamp.prog_ten]
  have s := (ticket a A F ⊗ₛ ticket a B F).slide (ticket a (A*B) F) (.refl _) (by
    intro i p j k
    simp [← imp_and]; erw [Prod.ext_iff]) (by
    funext i
    simp [ticket,Stamp.ten,Fan.scalar,Real.log_mul (A.dim_pos i).ne' (B.dim_pos i).ne',
      ← Complex.exp_add]
    ring_nf)
  rw [Reindex.mat_refl,Program.push_one] at s
  rw [s]
  exact rep_ticket ..

theorem perm_cap (ha : a.Rated A) (σ : Reindex A B) (F) :
    σ ◂ₛ cap ha F = cap (ha.perm σ) F := by
  apply ((rep_ticket ha F).act _).unique
  rw [Gate.mat_perm,Stamp.slide _ (ticket a B F)]
  · exact rep_ticket ..
  · intro i p j k; simp
  · funext i; simp [ticket,Fan.scalar,Shape.dim,σ.card_eq]

theorem wire_act (ha : a.Rated A) (t) (g : Gate a.env A A) (hg : g.change.Unitary) :
    (cap ha (wire t)).act g = cap ha (wire t) := by
  apply ((rep_ticket ha (wire t)).act g).unique
  erw [Stamp.single (B:=1) _ (fun i => point 0 (a.lam i) t)
    (fun _ => .leg 0 _) (fun _ _ => PUnit.unit) _ _ hg]
  · exact rep_ticket ..
  · simp
  · intro i p j k; simp [eq_comm]

namespace Axon

def Reads (x : Axon a.env A) (F : Fan) : Prop :=
  ∃ X : Stamp a A, x.Rep X.prog ∧ ∀ i p, p ∈ F.edge 0 (a.lam i) →
    ∀ j k, (X.lay.rack i).same p j k → j = k

variable {x : Axon a.env A} {y : Axon a.env B} {F : Fan}

theorem Reads.ten (hx : x.Reads F) (hy : y.Reads F) : (x ⊗ₛ y).Reads F := by
  obtain ⟨X,u,h⟩ := hx
  obtain ⟨Y,v,g⟩ := hy
  exact ⟨X ⊗ₛ Y,by rw [Stamp.prog_ten]; exact u.ten v,
    fun i p hp j k e => Prod.ext (h i p hp _ _ e.1) (g i p hp _ _ e.2)⟩

theorem Reads.perm (hx : x.Reads F) (σ : Reindex A B) : (σ ◂ₛ x).Reads F := by
  obtain ⟨X,u,h⟩ := hx
  exact ⟨σ ◂ₛ X,by rw [Stamp.prog_perm]; exact u.act (.perm σ),
    fun i p hp j k e => (σ i).symm.injective (h i p hp _ _ e)⟩

theorem Reads.cap (ha : a.Rated A) (G : Fan) (l : G.lo ≤ F.lo) (r : F.hi ≤ G.hi) :
    (Cap.cap ha G).Reads F := by
  let H : Fan := {
    G with taps := G.taps ∪ F.taps
           lo_mem := Finset.mem_union_left _ G.lo_mem
           hi_mem := Finset.mem_union_left _ G.hi_mem
           within := fun t ht => (Finset.mem_union.mp ht).elim (G.within t)
             (fun h => ⟨l.trans (F.within t h).1,(F.within t h).2.trans r⟩)
  }
  rw [cap_eq ha (F:=G) (G:=H) rfl rfl]
  refine ⟨_,rep_ticket ha H,fun i p hp j k e => (ticket_same ..).mp e ?_⟩
  exact Finset.image_subset_image Finset.subset_union_right hp

theorem Reads.diagonal (hx : x.Reads F)
    (g : Gate a.env A A) (hg : g.change.Unitary)
    (hd : ∀ i j k, j ≠ k → g.mat i j k = 0) :
    x.act g = x := by
  obtain ⟨X,u,h⟩ := hx
  refine (u.act g).unique ?_
  erw [X.single (B:=A) (fun i => point 0 (a.lam i) F.lo)
    X.lay.rack (fun _ => id) _ _ hg hd]
  · exact u
  · intro i p j k
    rw [Rack.same_prod,Rack.same_leg]
    exact and_iff_left_of_imp fun e ep => h i p (ep ▸ F.edge_lo ..) _ _ e

theorem Reads.control (hx : x.Reads F) (hb : a.Rated B)
    (σ : Reindex (A * B) (A * B)) (hσ : ∀ i p, (σ i p).1 = p.1) :
    σ ◂ₛ (x ⊗ₛ Cap.cap hb F) = x ⊗ₛ Cap.cap hb F := by
  obtain ⟨X,u,h⟩ := hx
  have r := u.ten (rep_ticket hb F)
  rw [← Stamp.prog_ten] at r
  refine (r.act (.perm σ)).unique ?_
  rw [Gate.mat_perm,Stamp.slide _ _ _ _ (Eq.refl _)]
  · exact r
  intro i p j k
  by_cases hp : p ∈ F.edge 0 (a.lam i)
  · have e a b : (X.lay.rack i).same p a b ↔ a = b :=
      ⟨h i p hp a b,by rintro rfl; simp⟩
    simp [e,hp,← Prod.ext_iff]
    exact (σ i).injective.eq_iff
  · simp [hp,hσ]

theorem Reads.control_wire {t} (hx : x.Reads (wire t)) (hb : a.Rated B)
    (g : Gate a.env (A * B) (A * B)) (hg : g.change.Unitary)
    (hc : ∀ i (p q : (A * B) i), p.1 ≠ q.1 → g.mat i p q = 0) :
    (x ⊗ₛ Cap.cap hb (wire t)).act g = x ⊗ₛ Cap.cap hb (wire t) := by
  obtain ⟨X,u,h⟩ := hx
  have r := u.ten (rep_ticket hb (wire t))
  rw [← Stamp.prog_ten] at r
  refine (r.act g).unique ?_
  erw [Stamp.single (B:=A) _ (fun i => point 0 (a.lam i) t)
    X.lay.rack (fun _ => Prod.fst) _ _ hg hc]
  · exact r
  intro i p j k
  simp only [Stamp.ten_same,ticket_same,Rack.same_prod,Rack.same_leg,
    wire_edge,Finset.mem_singleton]
  refine and_congr_right fun e => ⟨fun g hp => congrArg Prod.snd (g hp.symm),
    fun g hp => Prod.ext (h i p (by simp [← hp]) _ _ e) (g hp.symm)⟩

end Axon
end Cap
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
