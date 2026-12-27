module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Groove

/-!
# Tape on a rectangular groove
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat Msg Node Tile

variable {C : Context} {W : WX C} {m : Msg} {ℓ : Nat.Primes}
  {b : m.Bind ℓ} {R : Reel W b} {n : ℕ}
variable {i j : W.I}

/-- Twist as a function of pivot. -/
structure Platter (m : Msg) (i j : W.I) where
  pair : Pair i j
  t : ℝ → W.T
  border (a) : Border (t a) j C.R.b
  fee (a c) : t a + m.drift i (a-c) = t c

def Platter.home (m : Msg) (P : Pair i j) (t₀ : W.T) (h : Border t₀ j C.R.b) :
    Platter m i j where
  pair := P
  t a := t₀ + m.drift i (-a)
  border _ := h.bump P.ne _ _
  fee a c := by rw [add_assoc, drift, ← bump_add]; congr 2; ring

variable [Subsingleton W.α]

namespace Platter

variable (L : Platter m i j)

/-- Slot [a,t). -/
abbrev arc (a t : ℝ) := m.groove i (L.t a) (time (t-a))

variable {a c s t : ℝ}

lemma shift (h : c ≤ a) (k : s ≤ t) :
    (L.arc a t).Up (L.arc c s) :=
  m.grow ⟨a-c,sub_nonneg.mpr h⟩ (L.fee a c)
    (max_le (by change s-c ≤ max (t-a) 0 + (a-c)
                linarith [le_max_left (t-a) 0])
      (add_nonneg (le_max_right ..) (sub_nonneg.mpr h)))

lemma stripe (h : c ≤ a) (k : a ≤ t) :
    (L.arc a t).Stripe (L.arc c t) (L.arc c a) :=
  m.stripe (by rw [time_eq (sub_nonneg.mpr h),L.fee])
    (by rw [time_eq (sub_nonneg.mpr h),time_eq (sub_nonneg.mpr k),
            time_eq (sub_nonneg.mpr (h.trans k))]; ring)

lemma mute (h : t ≤ a) (p : ((L.arc a t).node R n).Val 1) : p = 0 := by
  revert p
  rw [arc,time_zero (sub_nonpos.mpr h)]
  exact fun p => m.muted p

variable (R)

abbrev X (a t) := ∀ n, ((L.arc a t).node R n).Val 1

def put (h : c ≤ a) (k : s ≤ t) : L.X R a t →+ L.X R c s where
  toFun x n := (L.shift h k).see.go (x n)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

abbrev In (a t) := (L.arc a t).col R (m.word i 0)
abbrev Log (a t) := m.Ch ℓ →+ L.X R a t

def log : L.In R a t →+ L.Log R a t where
  toFun x := {
    toFun r n := recd (here n x) r
    map_zero' := funext fun _ => map_zero _
    map_add' _ _ := funext fun _ => map_add _ _ _ }
  map_zero' := AddMonoidHom.ext fun r => funext fun n => by
    change recd (here n 0) r = 0
    simp
  map_add' x y := AddMonoidHom.ext fun r => funext fun n => by
    change recd (here n (x+y)) r = recd (here n x) r + recd (here n y) r
    simp

def written : AddSubgroup (L.In R a t) where
  carrier := {p | Wrote p}
  zero_mem' := R.rig.lift_zero _
  add_mem' := Rig.Lift.add
  neg_mem' := by
    intro p h
    rw [← zero_sub]
    exact (R.rig.lift_zero _).sub h


lemma log_put (h : c ≤ a) (k : s ≤ t) (x : L.In R a t) :
    L.log R ((L.shift h k).go x) = (L.put R h k).comp (L.log R x) :=
  AddMonoidHom.ext fun _ => funext fun _ => (L.shift h k).see.recd_go m.hears m.hears _ _

variable [Nonempty W.α]

lemma lit (a t) : (L.arc a t).Lit (m.word i 0) :=
  m.lit L.pair (L.border a) C.R.b_pos.le (m.centered ..)


def tape : b.Tape where
  X := L.X R
  put := L.put R
  put_put l o h k _ := funext fun _ => (L.shift h k).see.chain (L.shift l o).see _
  put_id _ := funext fun _ => Node.Up.self (.refl _) _
  inj {a c t} h := by
    intro x y e
    funext n
    rcases le_total a t with k|k
    · exact (L.stripe h k).inj (L.shift h le_rfl) (congrFun e n)
    · exact (L.mute k _).trans (L.mute k _).symm
  muted k _ := funext fun _ => L.mute k _
  can := (L.written R).map (L.log R)
  put_mem h k _ := by
    rintro ⟨x,hx,rfl⟩
    exact ⟨_,(L.shift h k).write hx,L.log_put R h k x⟩
  retract {a c t} h k := by
    let fst := L.shift h (le_refl t)
    let snd := L.shift (le_refl c) k
    rintro _ ⟨x,hx,rfl⟩ e
    have z n : snd.see.go (here n x) = 0 := by
      apply m.hears.inj
      rw [map_zero]
      exact AddMonoidHom.ext fun r => (snd.see.recd_go m.hears m.hears _ r).trans (congrFun (e r) n)
    obtain ⟨y,hy,e⟩ := (L.stripe h k).retract fst snd (L.lit ..) hx z
    refine ⟨_,⟨_,hy,rfl⟩,?_⟩
    rw [← L.log_put]
    exact AddMonoidHom.ext fun r => funext fun n => congrArg (fun p => recd p r) (e n)


variable {R}
lemma target
    {D} (pos : 0 ≤ D) (x : L.In R 0 D)
    (paid : R.rig.Lift ((L.arc 0 D).sh.rig _ _) (x ≫ b.toUnit.π (L.arc 0 D).sh i (L.t 0) 0))
    (pure : ∀ n r, recd (here n x) (r * b.U) = recd (here n x) r) :
    (L.tape R).Target (L.log R x) := by
  obtain ⟨g,w,e⟩ :=
    (b.toUnit.π_split (time (D-0)) 0 L.pair (L.border 0) C.R.b_pos.le b.high).exists_sec
  let y : L.In R 0 D := (x ≫ b.toUnit.π _ _ _ _) ≫ g
  have hy : Wrote y := paid.comp w
  have ei : y ≫ b.toUnit.π _ _ _ _ = x ≫ b.toUnit.π _ _ _ _ :=
    (Category.assoc ..).trans ((congrArg _ e).trans (Category.comp_id _))
  constructor
  intro K p
  obtain ⟨z,hz,rfl'⟩ := (L.stripe pos p).back (L.shift pos le_rfl) (L.shift le_rfl p)
    (L.lit ..) (L.lit ..) hy
  refine ⟨_,⟨_,hz,rfl⟩,1,one_ne_zero,fun r => ?_⟩
  rw [one_smul]
  change (L.put R le_rfl p).comp (L.log R z) _ = _
  rw [← L.log_put,rfl']
  funext n
  change recd (here n y) _ = recd (here n x) _
  rw [← pure n r,m.hears.trace,m.hears.trace]
  exact R.head.through_π m.hears _ _ (congrFun ei (R.v n)) _

lemma project (loops : (L.tape R).Loops) (cases : b.Flat ∨ Nonempty b.Fold)
    {D} (pos : 1 ≤ D) (x : L.In R 0 D)
    (paid : R.rig.Lift ((L.arc 0 D).sh.rig _ _) (x ≫ b.toUnit.π (L.arc 0 D).sh i (L.t 0) 0))
    (pure : ∀ n r, recd (here n x) (r * b.U) = recd (here n x) r) :
    ∃ (y : L.In R 0 D) (z : ℤ), Wrote y ∧ z ≠ 0 ∧ ∀ n, here n y = z • here n x := by
  obtain ⟨z,nz,y,wy,e⟩ := Bind.Tape.project loops cases pos
    (L.target (zero_le_one.trans pos) x paid pure)
  have : L.log R y = L.log R (z • x) :=
    e.trans (map_zsmul _ _ _).symm
  exact ⟨y,z,wy,nz,fun n => by
    rw [← map_zsmul]
    exact m.hears.inj (AddMonoidHom.ext fun r => congrFun (DFunLike.congr_fun this r) n)⟩


end Platter
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
