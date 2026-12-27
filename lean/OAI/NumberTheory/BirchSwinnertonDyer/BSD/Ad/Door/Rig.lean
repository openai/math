module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Stock.Level
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Tangent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Move
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Accessor

/-!
# Rig for a tile

Finite marking tower for the **joint** track representation of the batch.
At an active step we still work on just a single base line.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Cal Common.TruncPath

variable {B : Latch} {t : Tip B.U} {a : Arc t.base B.one}
  (b : Batch B t a) (T : Tile)

@[expose] def Batch.auxGal : B.G →* Matrix b.I b.I ℤ_[2] :=
  blockHom fun i => (b.seed i).auxGal

structure Rig where
  S : Stock B t
  send : (b.J → S.G) →* Equiv.Perm (T.mail b.I)
  walk (γ) : send (S.mon ∘ γ) = deck b T γ
  aux (g) : send (fun _ => S.ρ (B.atAux t a g)) = stampHom T.B.width b.auxGal g
  tip (g) : send (fun _ => S.ρ (B.tangent t g)) = stampHom T.B.width b.gal g

namespace Rig
variable {b T} (R : Rig b T)

@[expose] def single (i : b.J) : R.S.G →* Equiv.Perm (T.mail b.I) :=
  R.send.comp (MonoidHom.mulSingle (fun _ => R.S.G) i)

lemma single_apply (i) (g) : R.single i g = R.send (Pi.mulSingle i g) := rfl

lemma single_walk (i γ) : R.single i (R.S.mon γ) = deck b T (Pi.mulSingle i γ) := by
  rw [single_apply,← R.walk]
  congr 1; ext j
  by_cases h : j = i <;> simp [h]

lemma move (n : ℤ) (g) :
    R.send (fun _ => R.S.mon t.turn ^ n * R.S.ρ (B.tangent t g)) = (Cal.move b T n g).toEquiv := by
  rw [move_eq, ← R.walk, ← R.tip, ← map_mul]
  congr 1; funext; simp

lemma passive (i : b.J) (p q : b.J → R.S.G) (e : ∀ j, j ≠ i → p j = q j) :
    ∃ P, (∀ g, Commute P (R.single i g)) ∧
      R.send p = P * R.single i (p i) ∧ R.send q = P * R.single i (q i) := by
  let s j := if j = i then 1 else p j
  refine ⟨R.send s,fun g => Commute.map ?_ R.send,?_,?_⟩
  · unfold Commute SemiconjBy
    ext j; by_cases h : j = i <;> simp [s,h]
  · rw [single_apply, ← map_mul]
    congr 1; ext j; by_cases h : j = i <;> simp [s,h]
  · rw [single_apply, ← map_mul]
    congr 1; ext j; by_cases h : j = i
    · simp [s,h]
    · simp [s,h,e j h]

variable (b T)
open Matrix
variable (d : ∀ i, Track (B.probe t) →* Matrix (b.ι i) (b.ι i) ℤ_[2])

private def joint : (b.J → Track (B.probe t)) →* Matrix b.I b.I ℤ_[2] :=
  blockHom fun i => (d i).comp (Pi.evalMonoidHom _ i)

private lemma congr_joint {p q : b.J → Track (B.probe t)} (n)
    (h : ∀ k, Stock.red n ((blockHom d) (p k)) = Stock.red n ((blockHom d) (q k))) :
    Stock.red n (joint b d p) = Stock.red n (joint b d q) := by
  ext ⟨i,s⟩ ⟨j,t⟩
  change PadicInt.toZModPow n (blockDiagonal' (fun k => d k (p k)) ⟨i,s⟩ ⟨j,t⟩) =
    PadicInt.toZModPow n (blockDiagonal' (fun k => d k (q k)) ⟨i,s⟩ ⟨j,t⟩)
  by_cases e : i = j
  · subst j
    have a := congrArg (fun M => M ⟨i,s⟩ ⟨i,t⟩) (h i)
    change PadicInt.toZModPow n (blockDiagonal' (fun k => d k (p i)) ⟨i,s⟩ ⟨i,t⟩) =
      PadicInt.toZModPow n (blockDiagonal' (fun k => d k (q i)) ⟨i,s⟩ ⟨i,t⟩) at a
    simpa using a
  · rw [blockDiagonal'_apply_ne _ _ _ e, blockDiagonal'_apply_ne _ _ _ e]

private lemma exists_send (S : Stock B t) (hs : S.Level (blockHom d) T.B.width) :
    ∃ send : (b.J → S.G) →* Equiv.Perm (T.mail b.I),
      ∀ p, send (S.ρ ∘ p) = stampHom T.B.width (joint b d) p := by
  let f : (b.J → Track (B.probe t)) →* (b.J → S.G) := .piMap fun _ => S.ρ
  have hf : Function.Surjective f := by
    intro g
    choose p hp using fun i => S.surj (g i)
    exact ⟨p,funext hp⟩
  have eq (p q) (h : f p = f q) :
      stampHom T.B.width (joint b d) p = stampHom T.B.width (joint b d) q :=
    congrArg AddEquiv.toEquiv (stamp_congr _ (congr_joint b d _ fun i =>
      (hs _ _).mp (congrFun h i)))
  have le : f.ker ≤ (stampHom T.B.width (joint b d)).ker := by
    intro p hp; rw [MonoidHom.mem_ker,eq p 1 (by rw [map_one]; exact hp),map_one]
  refine ⟨f.liftOfSurjective hf ⟨_,le⟩,fun p => ?_⟩
  rw [show S.ρ ∘ p = f p from rfl]
  simp

private lemma stamp_eq {G H : Type*} [Group G] [Group H]
    {I : Type} [Fintype I] [DecidableEq I]
    (f : G →* Matrix I I ℤ_[2]) (g : H →* Matrix I I ℤ_[2]) (n : ℕ)
    (x y) (e : f x = g y) : stampHom n f x = stampHom n g y :=
  congrArg AddEquiv.toEquiv (stamp_congr _ (by rw [e]))

/-- One low stock supports all tiles of positive width; logarithmic size bound. -/
theorem available :
    ∃ low : Stock B t, ∀ T : Tile, 1 ≤ T.B.width → ∃ R : Rig b T,
      R.S.Over low ∧ Real.log R.S.size.val ≤ ((T.l : ℝ) + T.h) * (Nat.card b.I : ℝ)^2 * T.r := by
  choose d hc hs ht ha using fun i => lantern_iff.mp (b.seed i).arith
  have cf : Continuous (blockHom d) := (continuous_pi hc).matrix_blockDiagonal'
  obtain ⟨low,hl⟩ := Stock.exists_level _ cf 1
  refine ⟨low,fun T hT => ?_⟩
  obtain ⟨S,h⟩ := Stock.exists_level _ cf T.B.width
  have size : Real.log S.size.val ≤ ((T.l : ℝ) + T.h) * (Nat.card b.I : ℝ)^2 * T.r := by
    refine h.log_size.trans ?_
    have hr : (T.m : ℝ) * Real.log 2 ≤ T.r := by rw [← T.log_k]; exact le_max_right ..
    rw [Tile.B,band_width,Nat.cast_mul,Nat.cast_add,mul_right_comm (_+_) (T.m:ℝ),mul_assoc (_*_)]
    gcongr
  obtain ⟨send,he⟩ := exists_send b T d S h
  refine ⟨⟨S,send,?_,?_,?_⟩,h.over hl le_rfl hT,size⟩
  · intro γ
    rw [show S.mon ∘ γ = S.ρ ∘ (B.spin t ∘ γ) from funext (fun _ => S.mon_apply _),
      he, deck]
    apply stamp_eq
    change blockDiagonal' (fun i => d i (B.spin t (γ i))) =
      (b.M γ).map (algebraMap ℤ ℤ_[2])
    rw [b.M_apply,blockDiagonal'_map _ _ (map_zero _)]
    exact congrArg blockDiagonal' (funext (fun _ => hs ..))
  · intro g
    refine (he (fun _ => B.atAux t a g)).trans (stamp_eq _ _ _ _ _ ?_)
    exact congrArg blockDiagonal' (funext (fun _ => ha ..))
  · intro g
    refine (he (fun _ => B.tangent t g)).trans (stamp_eq _ _ _ _ _ ?_)
    exact congrArg blockDiagonal' (funext (fun _ => ht ..))

end Rig

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
