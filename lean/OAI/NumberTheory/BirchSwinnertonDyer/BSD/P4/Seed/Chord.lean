module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Alto
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Catalog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.EffectiveBack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.GridShot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Splice.White

/-!
# The song test

Identifying the modification on a p-window: the song acts by
window multipliers; up to pointwise (hence actual) row equivalence,
its matrix gives the white coordinates of the effective map.
Thus being killed by it is the condition cutting out the modified
sections in our wide scalar wire.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Preadditive Limits P2 P3 Log _root_.MeasureTheory MeasureTheory SimpleFunc

section
variable {Ω : Type*} [MeasurableSpace Ω] {A : Type*} [Ring A] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (X Y : Matrix ι ι (SimpleFunc Ω A))

private lemma freeze :
    ∃ x : SimpleFunc Ω (Matrix ι ι A), ∀ θ, x θ = X.map (evalRingHom θ) := by
  refine ⟨∑ i, ∑ j, (X i j).map (Matrix.single i j), fun θ => ?_⟩
  change evalRingHom θ _ = _
  simp only [map_sum]
  exact Matrix.matrix_eq_sum_single _ |>.symm

private lemma row_multiple (h : ∀ θ, ∃ a, a * X.map (evalRingHom θ) = Y.map (evalRingHom θ)) :
    ∃ a, a * X = Y := by
  obtain ⟨x,hx⟩ := freeze X
  obtain ⟨y,hy⟩ := freeze Y
  obtain ⟨a,ha⟩ := pointwise_choice₂ (fun x y a => a * x = y) x y (by simpa [hx,hy])
  refine ⟨.of fun i j => a.map (fun M => M i j), matrix_ext fun θ => ?_⟩
  rw [Matrix.map_mul, ← hx, ← hy]
  exact ha θ

private lemma freeze_together (h : ∀ θ, Together (X.map (evalRingHom θ)) (Y.map (evalRingHom θ))) :
    Together X Y :=
  ⟨row_multiple X Y (fun θ => (h θ).1),row_multiple Y X (fun θ => (h θ).2)⟩

end

variable {R : Realization} {p : Nat.Primes}

public theorem weight (P : Primary) (lo : P.Low) (p : Nat.Primes) : Frame.weight (P.obj.matRep p) :=
  lo.drWeights.localRep p


private lemma shoot_at (P : Primary) (lo : P.Low) (c) (n : ℕ) (θ : Phase p) :
    ((P.obj.matRep p).globalShoot n c).map (evalRingHom θ) =
      Frame.nativeMod (P.obj.matRep p) (freq p c θ) n θ.rep.g := by
  let T := P.obj.matRep p
  have w := weight P lo p
  refine Matrix.map_injective WLoc.ι_injective ?_
  dsimp only
  rw [Frame.ι_nativeMod _ _ _ _ w]
  change ((T.globalShoot n c).map (mapRingHom WLoc.ι)).map (evalRingHom θ) = _
  rw [MatRep.DRWeights.globalShoot w, ← MIso.inv_map, MatRep.phaseEt_eval,
    MIso.inv_mul, MIso.inv_map (T.actIso _), MatRep.inv_actIso]

namespace Chord

variable {s : Loom R p} (v : Voice) (lo : v.P.Low)
  {song : Matrix v.m v.m (Mist p)}

include lo in
private lemma row_equiv {n} (same : Frame.Tuned (v.P.obj.matRep p) v.c n song) :
    Together ((v.P.obj.matRep p).globalShoot n v.c) (song.map (Mist.red p n)) := by
  apply freeze_together
  intro θ
  rw [shoot_at _ lo]
  exact same θ


section

variable {A : Type*} [Ring A] {ι : Type*} [Fintype ι]
  {C : Type*} [Category* C] [Preadditive C] {X Y : C}
  (H : A →+* End Y) (y : ι → (X ⟶ Y))

private def silent (M : Matrix ι ι A) : Prop :=
  ∀ i, ∑ j, (y j ≫ H (M i j)) = 0

private lemma silent_mul (M N : Matrix ι ι A) (h : silent H y M) :
    silent H y (N*M) := by
  intro i
  simp only [Matrix.mul_apply,map_sum,_root_.map_mul,End.mul_def]
  change ∑ j, (y j ≫ ∑ k, H (M k j) ≫ H (N i k)) = _
  simp only [comp_sum,← assoc]
  rw [Finset.sum_comm]
  simp only [← sum_comp,h _,zero_comp,Finset.sum_const_zero]

private lemma silent_iff {M N : Matrix ι ι A} (e : Together M N) :
    silent H y M ↔ silent H y N :=
  ⟨fun h => let ⟨a,ha⟩ := e.1; ha ▸ silent_mul H y M a h,
    fun h => let ⟨a,ha⟩ := e.2; ha ▸ silent_mul H y N a h⟩

end


open SharedCat

variable [R.World]
section

variable (s) (n : ℕ) (t : ℝ)

private abbrev cuts := [mark p (s.pane t)]

private lemma awake (u) :
    QSlot.Live ((s.table n).X u) [(s.table n).net.c ()] (cuts s t) := by
  rw [cuts,Loom.mark_eq]
  exact (s.moored n).live _

private abbrev strip :=
  ((s.table n).eta v.w).strip () ((s.table n).unary_basis_ins _ _ _)

private abbrev parts :=
  (strip s v n).parts (cuts s t) (awake s n t 1) (awake s n t v.w)

private abbrev hit :=
  ((s.table n).sky 1).act () (awake s n t 1)

private lemma plain (i j) :
    ((v.sing (s.table n) j).qslot (cuts s t)).nat ≫ (parts s v n t).π i =
    hit s n t ((v.P.obj.matRep p).globalShoot n v.c i j) := by
  rw [Sat.nat_qslot]
  erw [(s.table n).nat_evalX_effective v.P () v.c]
  apply (strip s v n).back0_π
  exact congrArg (fun M => M i j) ((s.table n).globalShoot_basis v.P () v.c)


local instance (D : Pole) : (view (s.table n) D).Additive := by
  unfold view
  infer_instance

private abbrev drum (D) :=
  ((view (s.table n) D).mapEndRingHom _).comp (hit s n t)

private abbrev y (D) {X} (f : X ⟶ (R.eye p n).obj (Amp.arr v.m (s.win t))) (j : v.m) :=
  f ≫ Amp.tip (R.eye p n) v.m _ j ≫ glass (s.table n) (s.pane t) D


private lemma test_cut (D) {X} (f : X ⟶ (R.eye p n).obj (Amp.arr v.m (s.win t))) :
    f ≫ v.cut (s.table n) (s.pane t) D = 0 ↔
      silent (drum s n t D) (y s v n t D f) ((v.P.obj.matRep p).globalShoot n v.c) := by
  let P := (parts s v n t).map (view (s.table n) D)
  have e (i) : (f ≫ v.cut (s.table n) (s.pane t) D) ≫ P.π i =
      ∑ j, y s v n t D f j ≫ drum s n t D ((v.P.obj.matRep p).globalShoot n v.c i j) := by
    erw [Voice.cut,Amp.row,comp_sum,sum_comp]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    erw [y,assoc,assoc,assoc,assoc,assoc]
    unfold P
    erw [Parts.map_π,← Functor.map_comp,plain]
    rfl
  constructor
  · intro h i
    rw [← e,h,zero_comp]
  · exact fun h => P.π_ext (fun i => by rw [e,h i,zero_comp])

end


variable {n : ℕ} {t : ℝ} {D : Pole}

include lo

public lemma test_song (same : Frame.Tuned (v.P.obj.matRep p) v.c n song)
    (file : File p (s.pane t) D)
    (g : (R.eye p n).obj (Amp.arr v.m (s.win t)) ⟶
      (R.eye p n).obj (Amp.arr v.m (s.win t)))
    (hg : ∀ i j, Amp.entry (R.eye p n) g i j = s.helm n t (song i j))
    {X} (f : X ⟶ (R.eye p n).obj (Amp.arr v.m (s.win t))) :
    f ≫ v.cut (s.table n) (s.pane t) D = 0 ↔ f ≫ g = 0 := by
  rw [test_cut,silent_iff _ _ (row_equiv v lo same)]
  let a := glass (s.table n) (s.pane t) D
  have : IsIso a := iso_glass _ file
  have e (i) : ((f ≫ g) ≫ Amp.tip (R.eye p n) _ _ i) ≫ a =
      ∑ j, y s v n t D f j ≫ drum s n t D (song.map (Mist.red p n) i j) := by
    erw [assoc f, Amp.tip_comp, sum_comp]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold a
    erw [hg, y, assoc, assoc, assoc, assoc, s.helm_glass n file]
    rfl
  constructor
  · intro h
    apply Amp.tip_ext (R.eye p n)
    intro i
    erw [← cancel_mono a,e,h i,zero_comp,zero_comp]
  · intro h i
    erw [← e,h,zero_comp,zero_comp]

public lemma kernel (same : Frame.Tuned (v.P.obj.matRep p) v.c n song)
    (d : Cut ℝ)
    (fee : D + v.fee (s.table n) ≤ D + pRise p d)
    (file : File p (s.pane t) (D + pRise p d))
    (depth : (s.pane t).depth = pRise p d)
    (g : Amp.arr v.m (s.win t) ⟶ Amp.arr v.m (s.win t))
    (hg : ∀ i j, Amp.entry (R.eye p n) ((R.eye p n).map g) i j = s.helm n t (song i j)) :
    Voice.KernelOf (v.beta (s.table n) fee)
      ((R.eye p n).map (v.note (s.table n) (s.pane t) _ ≫ g)) := by
  obtain ⟨z,h⟩ := v.kernel_beta (s.table n) lo D d fee file depth
  rw [Functor.map_comp]
  constructor
  · erw [← assoc, ← test_song v lo same file _ hg,assoc,z]
  · intro X f hf
    apply h
    erw [← assoc, test_song v lo same file _ hg,assoc,hf]

end Chord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
