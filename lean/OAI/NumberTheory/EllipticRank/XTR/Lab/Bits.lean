module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Reel
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Wall

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

variable {p : G.R} {X X' Y Y' Z W : E.Ray}

section Cut
variable {a b c : E.Cut}

theorem wall_compl_dim (h : IsCompl (wall p a) (wall p b)) :
    a.dim + b.dim =ₐ[p] 1 := by
  have i := h.inf_eq_bot; have s := h.sup_eq_top
  rw [← wall_inf,wall_eq_bot] at i
  rw [← wall_sup,wall_eq_top] at s
  trop only [i,s,a.valuation b]

/-- c covered by its parts in a and b. -/
def Ports {L : Type*} [Lattice L] (c a b : L) := c ≤ (c ⊓ a) ⊔ (c ⊓ b)

theorem ports_iff (h : Disjoint (wall p a) (wall p b)) :
    Ports (wall p c) (wall p a) (wall p b) ↔
      (c ⊓ a).dim + (c ⊓ b).dim =ₐ[p] c.dim := by
  have i : ((c ⊓ a) ⊓ (c ⊓ b)).dim =ₐ[p] 0 :=
    wall_eq_bot.mp (by
      apply bot_unique
      exact h (wall_mono p (inf_le_left.trans inf_le_right))
        (wall_mono p (inf_le_right.trans inf_le_right)))
  have l := (c ⊓ a).valuation (c ⊓ b)
  rw [Ports, ← wall_inf, ← wall_inf, ← wall_sup]
  have u : wall p (c ⊓ a ⊔ c ⊓ b) ≤ wall p c :=
    wall_mono _ (sup_le inf_le_left inf_le_left)
  constructor
  · intro g; trop only [i,l,wall_dim (le_antisymm u g)]
  · intro g; exact (wall_eq_of_dim u (by trop only [g,i,l])).ge

end Cut
namespace Ray

def high (p : G.R) (X : E.Ray) (i : ℤˢ) := wall p (X.cut i)

def OppBits (p : G.R) (X X' : E.Ray) :=
  ∀ i, IsCompl (X.high p i) (X'.high p (1-i))

def SplitBits (p : G.R) (Z X X' : E.Ray) :=
  ∀ j i, Ports (Z.high p j) (X.high p i) (X'.high p (1-i))

theorem Opp.bits (o : Opp p X X') (x : X.Integral) (x' : X'.Integral) :
    OppBits p X X' := by
  intro i
  have q :
      (X.cut i ⊓ X'.cut (1-i:ℤˢ)).dim +
        (1 - (X.cut i ⊔ X'.cut (1-i:ℤˢ)).dim) ≤
      (X + X').energy := by
    pilot E; intro w
    stage (X w) (X' w) [x w,x' w]
    intro a b _ _ ha hb
    rw [← ha,← hb]; split_ifs <;> xrtrop +cash
  rw [high,high,isCompl_iff,disjoint_iff,codisjoint_iff, ← wall_inf, ← wall_sup,
    wall_eq_bot,wall_eq_top]
  trop only [q,(X.cut i ⊔ X'.cut (1-i:ℤˢ)).unit,near_zero.mp o.cancel]

open Reel

/-- Cut splitting is equivalent to spin-pairing cancellation. -/
theorem spin_iff (o : OppBits p X X') (j i : ℤˢ) :
    Splits p (Z.bend (spin G j)) (X.bend (spin G i)) (X'.bend (spin G (1-i))) ↔
      Ports (Z.high p j) (X.high p i) (X'.high p (1-i)) := by
  have c := o i
  unfold high at c ⊢
  rw [Splits,spin_pair,spin_pair,ports_iff c.disjoint]
  constructor <;> intro h <;> trop only [wall_compl_dim c,h]

/-- For beams, literal splitting. -/
theorem beam_bits {F : Bay E p} (b : F.Beam X X') (c : F.Cal Z)
    (x : X.Whole p) (x' : X'.Whole p) (z : Z.Whole p) :
    SplitBits p Z X X' := by
  intro j i; rw [← spin_iff (b.opp.bits x.integral x'.integral),
    ← spin_flip x'.integral]
  exact (b.bendZ (spin_tame i) x x').splits (c.bendZ (spin_tame j) z)

/-- Converse: literal complements and splitting imply pairing cancellation. -/
theorem split_of_bits (o : OppBits p X X') (s : SplitBits p Z X X')
    (x : X.Whole p) (x' : X'.Whole p) (z : Z.Whole p) :
    Splits p Z X X' := by
  obtain ⟨r,n,m,u,v⟩ := x.fits x'
  obtain ⟨a,n',m',b⟩ := z
  let R : Reel p := ⟨r,n,m⟩
  let Q : Reel p := ⟨a,n',m'⟩
  have sh := R.short
  have sh' := Q.short
  rw [Splits,Q.pair b,Q.pair b]
  focus_sum; intro j
  rw [pair_comm _ X,pair_comm _ X',R.pair u,R.pair v]
  rw [R.sum_back (fun t => (X'.bend (spin G t)).pair _) (by legal)]
  focus_sum; intro i
  exact ((spin_iff o _ _).mpr (s _ _)).eq

theorem le_high_of_near (x : X.Integral) (y : Y.Integral) (e : X ≈ᵣ[p] Y) (i : ℤˢ) :
    X.high p i ≤ Y.high p i := by
  have q : (X.cut i).leak (Y.cut i) ≤ X.d2 Y := by
    pilot E; intro w
    stage (X w) (Y w) [x w,y w]
    intro a b _ _ ha hb
    rw [← ha,← hb]; split_ifs <;> xrtrop +cash
  rw [high,high,wall_le]
  trop only [q,e]

theorem Near.high (e : X ≈ᵣ[p] Y) (x : X.Integral) (y : Y.Integral) (i) :
    X.high p i = Y.high p i :=
  le_antisymm (le_high_of_near x y e i) (le_high_of_near y x e.symm i)

theorem over_of_le (x : X.Whole p) (y : Y.Whole p)
    (h : ∀ i, X.high p i ≤ Y.high p i) : X.over Y =ₐ[p] 0 := by
  obtain ⟨r,n,m,a,b⟩ := x.fits y
  let R : Reel p := ⟨r,n,m⟩
  have sh := R.short
  rw [R.over a b]
  focus_sum; intro i
  trop only [wall_le.mp (h (R.mark i))]

theorem over_comm (X Y : E.Ray) : X.over Y - Y.over X = X.tr - Y.tr := by
  pilot E; intro w; stage (X w) (Y w); intros; trop

@[trop_trigger over] theorem over_nonneg (X Y : E.Ray) : 0 ≤ X.over Y := by
  pilot E; intro w; stage (X w) (Y w); intros; trop

theorem near_of_over (x : X.Whole p) (y : Y.Whole p)
    (a : X.over Y =ₐ[p] 0) (b : Y.over X =ₐ[p] 0) : X ≈ᵣ[p] Y := by
  obtain ⟨r,n,m,x,y⟩ := x.fits y
  let R : Reel p := ⟨r,n,m⟩
  have z : X.d2 Y ≤ (2*G.res' r R.mod) * (X.over Y + Y.over X) := by
    pilot E; intro w; stage (X w) (Y w) [x w,y w]
    push_cast; intro u v _ _ hu hv
    xtrop [u-v]
  have t : G.res r ≼ₐ[p] 1 := R.R_tame
  trop only [t,z,a,b]

theorem near_of_high (x : X.Whole p) (y : Y.Whole p)
    (e : ∀ i, X.high p i = Y.high p i) : X ≈ᵣ[p] Y :=
  near_of_over x y (over_of_le x y (fun i => (e i).le)) (over_of_le y x (fun i => (e i).ge))

end Ray
end OAI.NumberTheory.RankCircuits.XTR.Lab
