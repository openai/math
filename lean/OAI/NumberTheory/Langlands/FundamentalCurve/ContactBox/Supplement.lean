module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Engine.Test

/-!
# Enlarging an arbitrary system to one with a catalog
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


open Filter hiding map_bot map_inf map_sup map_top

private lemma descend {A B C : Type} [Lattice A] [BoundedOrder A]
    [Lattice B] [BoundedOrder B] [Ranked B] [Lattice C] [BoundedOrder C] [Ranked C]
    (f : BoundedLatticeHom A B) (g : BoundedLatticeHom A C)
    (hf : Function.Surjective f) (r : ∀ x, rk (g x) = rk (f x)) :
    ∃ h : BoundedLatticeHom B C, ∀ x, h (f x) = g x := by
  choose v e using hf
  let u := g ∘ v
  have le x y (l : f x ≤ f y) : g x ≤ g y := by
    rw [← gap_eq_zero,gap, ← map_inf,r,r,map_inf,inf_eq_left.mpr l,sub_self]
  have a x : u (f x) = g x := le_antisymm (le _ _ (e _).le) (le _ _ (e _).ge)
  refine ⟨{ toFun := u, map_inf' := ?_, map_sup' := ?_, map_bot' := ?_, map_top' := ?_},a⟩
  · intro x y; rw [← e x, ← e y, ← map_sup,a,a,a,map_sup]
  · intro x y; rw [← e x, ← e y, ← map_inf,a,a,a,map_inf]
  · rw [← map_top f,a,map_top]
  · rw [← map_bot f,a,map_bot]

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K] {I : Type} [Fintype I]

namespace Tray

variable (A B : Tray K I)

def sum : Tray K I where
  C := A.C ⊕ B.C
  D := A.D ⊕ B.D
  v := ⟨Sum.elim A.v.label B.v.label, fun
    | .inl c => A.v.pos c
    | .inr c => B.v.pos c⟩
  deck := ⟨Sum.elim A.deck.i B.deck.i,Sum.elim A.deck.j B.deck.j,A.c.sumMap B.c,
    Sum.elim A.deck.A B.deck.A,Sum.elim A.deck.F B.deck.F⟩
  well := {
    pos := fun | .inl c => A.well.pos c | .inr c => B.well.pos c
    width := fun | .inl c => A.well.width c | .inr c => B.well.width c }

def left : A.Route (A.sum B) (.refl _) 1 where
  g := .inl
  step := Sum.inl
  cartridge _ := rfl
  chip _ := rfl
  src _ := rfl
  tgt _ := rfl
  entry _ := (Light.right_one _).symm
  exit _ := (Light.right_one _).symm
  fresh := by
    rintro (d|d) h ⟨_,e⟩
    · exact h ⟨_,rfl⟩
    · cases e

def right : B.Route (A.sum B) (.refl _) 1 where
  g := .inr
  step := Sum.inr
  cartridge _ := rfl
  chip _ := rfl
  src _ := rfl
  tgt _ := rfl
  entry _ := (Light.right_one _).symm
  exit _ := (Light.right_one _).symm
  fresh := by
    rintro (d|d) h ⟨_,e⟩
    · cases e
    · exact h ⟨_,rfl⟩


end Tray

/-- Reindex, then add extra tray positions. -/
structure Supplement {ι κ : Type} (U : UFrame ι) (A : ι → Tray K I)
    (V : UFrame κ) (B : κ → Tray K I) where
  s : V.Reindex U
  link (n : κ) : (A (s n)).Route (B n) (.refl _) 1

namespace Supplement

variable {ι κ : Type} {U : UFrame ι} {A : ι → Tray K I}
    {V : UFrame κ} {B : κ → Tray K I} (p : Supplement U A V B)

def up {i j : I} {r} (a : Signal U A i j r) : Signal V B i j r where
  idx n := (a.idx (p.s n)).map (p.link n).step
  dot n := a.dot (p.s n)
  thin := a.thin.comp p.s.tendsto
  entries := by
    filter_upwards [p.s.tendsto.eventually a.entries] with n h
    obtain ⟨d,v⟩ := h
    refine ⟨(p.link n).step d,by rw [v.val];rfl,
      (p.link n).src d |>.trans v.src,(p.link n).tgt d |>.trans v.tgt, ?_,?_⟩
    · rw [(p.link n).entry,Pi.one_apply,Light.right_one,v.A]
    · rw [(p.link n).exit,Pi.one_apply,Light.right_one,v.F]

theorem enlarge [T2Space K] (U : UFrame ι) [U.CI] (A : ι → Tray K I) :
    ∃ (κ : Type) (V : UFrame κ) (B : κ → Tray K I),
      V.CI ∧ Nonempty (Supplement U A V B) ∧ Nonempty (Catalog V B) := by
  obtain ⟨P⟩ := Pool.exists_pool (K := K)
  let R := P.base 0
  let T := (R.tray I ·)
  let V := U.prod P.U
  let B (n : ι × P.ι) := (A n.1).sum (T n.2)
  let a : Supplement U A V B := ⟨U.prodFst P.U,fun _ => Tray.left ..⟩
  let b : Supplement P.U T V B := ⟨U.prodSnd P.U,fun _ => Tray.right ..⟩
  exact ⟨_,V,B,inferInstance,⟨a⟩,⟨fun i j r => b.up (R.catalog I i j r)⟩⟩

variable [U.CI] [V.CI] [HasRoll] {S : Site K} (E : Engine S) (w : Shape I)

/-- Measurement preserving embedding. -/
structure Cinema where
  h : BoundedLatticeHom ((E.street U A).b w).L ((E.street V B).b w).L
  rank (x) : rk (h x) = rk x
  cube {s} : UpperEvent s →
    h (((E.street U A).b w).cube.cut s) = ((E.street V B).b w).cube.cut s
  img {i j r} (a : Signal U A i j r) (x) :
    h (((E.test a).act w).img x) = ((E.test (p.up a)).act w).img (h x)
  pre {i j r} (a : Signal U A i j r) (x) :
    h (((E.test a).act w).pre x) = ((E.test (p.up a)).act w).pre (h x)

attribute [local instance 10] Ranked.metricSpace

theorem cinema : Nonempty (p.Cinema E w) := by
  let R n := E.rack (A n) w
  let Q n := E.rack (B n) w
  let l n : (R _).Placement (Q n) (p.link n) :=
    E.place _ (fun _ => S.D.one_mem) (fun _ => by simp)
  let X := E.film U A w
  let Y := E.film V B w
  let g : BoundedLatticeHom (∀ n, (R n).Out) (∀ n, (Q n).Out) :=
    { toFun := fun x n => (l n).lift (x (p.s n))
      map_top' := funext fun _ => map_top _
      map_bot' := funext fun _ => map_bot _
      map_sup' := fun _ _ => funext fun _ => map_sup ..
      map_inf' := fun _ _ => funext fun _ => map_inf .. }
  have rank (x) : rk (Y.cls (g x)) = rk (X.cls x) := by
    apply (div_left_inj' w.vol_pos.ne').mp
    exact tendsto_nhds_unique (Y.frac _) (((X.frac x).comp p.s.tendsto).congr
      fun n => ((l n).rk_lift _).symm)
  obtain ⟨h,e⟩ := descend X.cls (Y.cls.comp g) X.onto rank
  change ∀ x, h (X.cls x) = Y.cls (g x) at e
  have k x : rk (h x) = rk x := by
    obtain ⟨x,rfl⟩ := X.onto x
    rw [e,rank]
  have d x y : gap (h x) (h y) = 1 * gap x y := by rw [one_mul,gap,← map_inf,k,k,gap]
  have img {i j r} (a : Signal U A i j r) (x) :
      h ((X.act a).img x) = (Y.act (p.up a)).img (h x) := by
    obtain ⟨x,rfl⟩ := X.onto x
    rw [Film.act,X.img,e,e,Film.act,Y.img]
    apply congrArg Y.cls
    funext n
    change (l n).lift (((a.idx (p.s n)).elim 1 (R (p.s n)).test).img (x (p.s n))) =
      (((a.idx (p.s n)).map (p.link n).step).elim 1 (Q n).test).img ((l n).lift (x (p.s n)))
    cases a.idx (p.s n) with
    | none => rfl
    | some => exact (l n).img ..
  refine ⟨⟨h,k,?_,img,?_⟩⟩
  · intro s hs
    refine pad_cut _ _ h (continuous_gap_map 1 d) (fun i t => ?_) hs
    rw [Brick.cut,Brick.cut]
    change h (X.axis _ _) = Y.axis _ _
    rw [Film.axis,e,Film.axis]
    apply congrArg Y.cls; funext n
    simpa using! (l n).axis i t
  · intro i j r a x
    have z : End.Lifts h.toLatticeHom (endOf (X.act a)) (endOf (Y.act (p.up a))) := by
      intro y
      rw [show h.toLatticeHom ⊥ = ⊥ from map_bot h, bot_sup_eq]
      exact img ..
    have t := z.pre 1 d x
    rw [show h.toLatticeHom ⊤ = ⊤ from map_top h,top_inf_eq] at t
    exact t

end Supplement

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
