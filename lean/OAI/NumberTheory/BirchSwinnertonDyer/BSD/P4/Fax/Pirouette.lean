module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Platter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Field
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Bind.Bindings

/-!
# Scoring high if we can spin
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat Msg Node Tile

variable {C : Context} {W : WX C} {m : Msg} {ℓ : Nat.Primes}
  {b : m.Bind ℓ} {R : Reel W b} {n : ℕ}

/-- Fixed gauge; all two-axis returning loops. -/
def Spins (C : Context) (b : m.Bind ℓ) : Prop :=
  ∃ H : b.Head, ∀ {W : WX C} [Subsingleton W.α] [Nonempty W.α]
    (R : Reel W b), R.head = H → ∀ {i j : W.I} (L : Platter m i j), (L.tape R).Loops



section
variable {U V : Seen C.R W.b W.B} {u : Boxed U} {v : Boxed V} {x : U ⟶ V} {k : W.α}

private lemma positive {z : ℤ} {y : U ⟶ V} (h : u.Lift v y) (nz : z ≠ 0)
    (e : ∀ n, y (.mk k ℓ n) = z • x (.mk k ℓ n)) :
    ∃ (y : U ⟶ V) (z : ℕ), u.Lift v y ∧ z ≠ 0 ∧ ∀ n, y (.mk k ℓ n) = z • x (.mk k ℓ n) := by
  rcases z with p|p
  · exact ⟨_,p,h,fun r => nz (by rw [r]; rfl),fun n => by rw [e, Int.ofNat_eq_natCast,natCast_zsmul]⟩
  refine ⟨_,p+1,(u.lift_zero _).sub h,Nat.succ_ne_zero _,fun n => ?_⟩
  change 0 - y _ = _
  rw [e,zero_sub]
  simp

private lemma posit (r : Addr u) (s : Addr v)
    {z : ℤ} {y : U ⟶ V} (h : u.Lift v y) (nz : z ≠ 0)
    (e : ∀ n, y (.mk k ℓ n) = z • x (.mk k ℓ n)) :
    Primed (W.B k).s ℓ (r.signal s k x) := by
  obtain ⟨y,z,h,nz,e⟩ := positive h nz e
  obtain ⟨f,hf⟩ := (r.lift_iff s _).mp h
  exact Seed.unscale nz (Seed.of_red (f.raw k) (f.over k) (fun n =>
    r.signal_multiple s (.mk k ℓ n) (hf _) z (e n)))

end

variable [Subsingleton W.α] [Nonempty W.α]
variable {i j : W.I} (H : b.Head)
variable (cases : b.Flat ∨ Nonempty b.Fold)

include cases
private lemma tally (L : Platter m i j)
    (spin : ∀ (R : Reel W b), R.head = H → (L.tape R).Loops)
    {s : Cut ℝ} {d : ℕ} (pos : 1 ≤ s.val) (load : m.Loaded s 0 d)
    (ready : m.Ready i s (L.t 0) 0) :
    m.Hum i s (L.t 0) 0 d ℓ := by
  obtain ⟨D,p,rfl⟩ : ∃ D : ℝ, 1 ≤ D ∧ s = time (D-0) :=
    ⟨_,pos,Subtype.ext (by rw [sub_zero,time_eq s.2])⟩
  obtain ⟨⟨r⟩,⟨v⟩⟩ := ready
  refine ⟨r,v,fun k => ?_⟩
  let R : Reel W b := ⟨_,board (L.t 0),repr_of_addr ⟨r⟩,k,H⟩
  let q := m.line i (time (D-0))
  let a := (Msg.base q).turn (L.t 0)
  let x : L.In R 0 D := a.hom 1 ≫ m.tx q i _ 0 d
  have lift : R.rig.Lift (q.rig _ _) (x ≫ b.toUnit.π q i (L.t 0) 0) :=
    ((a.lift 1).comp (b.toUnit.txπ (L.t 0) (m.dials_line i _) load)).congr (Category.assoc ..).symm
  have pure (n row) : recd (here n x) (row * b.U) = recd (here n x) row := by
    rw [m.hears.trace]
    exact (Category.assoc ..).trans ((congrArg ((a.hom 1 (R.v n)) ≫ ·)
      (H.send _ _ m.hears load.paid row)).trans (Category.assoc ..).symm)
  obtain ⟨y,z,w,nz,e⟩ := L.project (spin R rfl) cases p x lift pure
  exact posit r v w nz e


omit cases

lemma Spins.score (spin : Spins C b)
    (cases : b.Flat ∨ Nonempty b.Fold)
    {s : Cut ℝ} {d : ℕ} (pos : 1 ≤ s.val) (load : m.Loaded s 0 d) :
    Score C m s d := by
  obtain ⟨H,spin⟩ := spin
  refine ⟨ℓ,?_⟩
  intro W _ _ i j ne names
  have border : Border (evening W) j C.R.b := ⟨rfl,rfl,(evening_spare j).width⟩
  let L := Platter.home m (i := i) ⟨ne,names⟩ _ border
  have e : L.t 0 = evening W := by simp [L,Platter.home,drift]
  rw [← e]
  exact tally H cases L (fun R h => spin R h L) pos load (by rw [e]; exact ready_evening ..)

open Filter in
theorem score_spins (a : m.ToUnit) (high : HighSeed a.proj m.p)
    (spin : ∀ ℓ (b : m.Bind ℓ), Spins C b)
    (s : Cut ℝ) (pos : 1 ≤ s.val) :
    ∀ᶠ d in clears, Score C m s d := by
  obtain ⟨ℓ,b,cases⟩ := Bind.bindings a high
  exact (m.load s 0).mono (fun _ l => (spin ℓ b).score cases pos l)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
