module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Warp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Emit
public import OAI.NumberTheory.Langlands.AbelSbBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.Sb.Prod

/-!
# Averaging two tapes by direct sum
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Double
open scoped Ac
open Filter

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}
variable {A B D : Bool → R.Bundle} {A' B' D' : R.Bundle}

/-- Unweighted sum. -/
def mix : Mix Bool where
  support := ⊤
  mass := 2
  has f x := f false + f true = x
  const a := (two_mul _).symm
  add := by rintro f g _ _ rfl rfl; exact add_add_add_comm ..
  mul := by rintro f _ rfl _; rw [add_mul]
  le := by
    rintro _ _ _ _ rfl rfl h
    have hh := eventually_top.mp h
    exact add_le_add (hh _) (hh _)
  congr := by
    rintro _ _ _ h e
    exact funext (eventually_top.mp e) ▸ h

/-! Bip arrows and cuts along comparison isomorphisms. -/
section
variable {C : Ac} {X Y Z : Bool → C} {X' Y' Z' : C}

abbrev Tie (X : Bool → C) (X' : C) := IsoA (bip (X false) (X true)) X'

def arr (e : Tie X X') (d : Tie Y Y') (f : ∀ i, Mor (X i) (Y i)) : Mor X' Y' :=
  e.inv ≫ₐ bip.map (f false) (f true) ≫ₐ d.hom

lemma arr_aid (e : Tie X X') : arr e e (fun _ => aid _) = aid _ := by simp [arr]

lemma arr_seq (e : Tie X X') (d : Tie Y Y') (c : Tie Z Z') (f g) :
    arr e d f ≫ₐ arr d c g = arr e c (fun i => f i ≫ₐ g i) := by
  simp [arr, ← bip.map_seq_map]

lemma arr_add (e : Tie X X') (d : Tie Y Y') (f g : ∀ i, Mor (X i) (Y i)) :
    arr e d (fun i => f i + g i) = arr e d f + arr e d g := by
  unfold arr
  rw [← Mor.seq_add, ← Mor.add_seq]
  congr 2
  apply bip.ext_in <;> simp [Mor.seq_add, Mor.add_seq]

lemma arr_zero (e : Tie X X') (d : Tie Y Y') :
    arr e d (fun _ => 0) = 0 := by
  simpa using (arr_add e d (fun _ => 0) (fun _ => 0)).symm

variable [Abel C]

def cut (e : Tie X X') (s : ∀ i, Sb (X i)) : Sb X' :=
  e.sub ((s false).prod (s true))

lemma cut_bot (e : Tie X X') : cut e (fun _ => ⊥) = ⊥ := by simp [cut]
lemma cut_top (e : Tie X X') : cut e (fun _ => ⊤) = ⊤ := by simp [cut]
lemma cut_sup (e : Tie X X') (s t : ∀ i, Sb (X i)) :
    cut e (fun i => s i ⊔ t i) = cut e s ⊔ cut e t := by
  rw [cut, Sb.prod_sup]
  exact e.sub.map_sup _ _
lemma cut_inf (e : Tie X X') (s t : ∀ i, Sb (X i)) :
    cut e (fun i => s i ⊓ t i) = cut e s ⊓ cut e t := by
  rw [cut, Sb.prod_inf]
  exact e.sub.map_inf _ _

lemma cut_push (e : Tie X X') (d : Tie Y Y') (f : ∀ i, Mor (X i) (Y i))
    (s : ∀ i, Sb (X i)) :
    cut d (fun i => (f i).push (s i)) = (arr e d f).push (cut e s) := by
  change d.hom.push _ = (arr e d f).push (e.hom.push _)
  rw [arr, ← Mor.seq_push, IsoA.hom_inv_seq, Mor.seq_push, Sb.push_map_prod]

lemma cut_pull (e : Tie X X') (d : Tie Y Y') (f : ∀ i, Mor (X i) (Y i))
    (s : ∀ i, Sb (Y i)) :
    cut e (fun i => (f i).pull (s i)) = (arr e d f).pull (cut d s) := by
  change e.hom.push _ = (arr e d f).pull (d.hom.push _)
  rw [e.push_eq_pull, arr, Mor.seq_pull, Mor.seq_pull, d.hom_monic.pull_push, Sb.pull_map_prod]

end

abbrev Ticket (A : Bool → R.Bundle) (A' : R.Bundle) :=
  Tie (fun i => (A i).obj) A'.obj

def fiber (x : Ticket A A') : Tie (fun i => (A i).gen) A'.gen :=
  ((A false).bip (A true)).mapIso A' x

lemma fiber_arr (x : Ticket A A') (y : Ticket B B') (f) :
    A'.map B' (arr x y f) = arr (fiber x) (fiber y) (fun i => (A i).map (B i) (f i)) := by
  unfold arr
  rw [Arith.Bundle.map_seq _ ((A false).bip (A true)),
    Arith.Bundle.map_seq _ ((B false).bip (B true)), Arith.Bundle.map_bip_map]
  rfl

def lift (F : AF R.C R.C) (x : Ticket A A') :
    Tie (fun i => F (A i).obj) (F A'.obj) :=
  (F.bipIso ..).symm.trans (F.iso x)

lemma lift_arr (F : AF R.C R.C) (x : Ticket A A') (y : Ticket B B') (f) :
    F.map (arr x y f) = arr (lift F x) (lift F y) (fun i => F.map (f i)) := by
  simp only [arr, AF.map_seq]
  change _ =
    (F.map x.inv ≫ₐ (F.bipIso ..).hom) ≫ₐ _ ≫ₐ (F.bipIso ..).inv ≫ₐ F.map y.hom
  rw [Mor.seq_assoc]
  congr 1
  rw [← Mor.seq_assoc (F.bipIso ..).hom, ← F.bipIso_natural, Mor.seq_assoc, IsoA.hom_inv_seq]

variable (P)

/-- Direct-sum transport. -/
@[implicit_reducible] def loom : Loom (fun _ : Bool => P) P where
  lens := .id
  mix := mix
  ticket := Ticket
  send := arr
  loc p a b x y := arr (lift (P.reduce p a b) x) (lift (P.reduce p a b) y)

/-- Warp: sum on both generic and local cuts. -/
@[implicit_reducible] def warp : Warp (loom P) where
  cut x s s' := cut (fiber x) s = s'
  win p a b x := cut (lift (P.reduce p a b) x)

lemma vary : (loom P).Vary := by
  intro A A' x B' e
  refine ⟨x.trans e, ?_⟩
  change x.inv ≫ₐ bip.map (aid _) (aid _) ≫ₐ x.hom ≫ₐ e.hom = e.hom
  simp

private lemma cut_rank {X : Bool → R.G} {X'} (e : Tie X X') (s : ∀ i, Sb (X i)) :
    mix.has (fun i => rk (s i)) (rk (cut e s)) := by
  change _ + _ = (len R.G).sb (e.hom.push _)
  rw [(len R.G).sb_push_monic e.hom_monic, (len R.G).sb_prod]
  rfl

private lemma cut_deg {X : Bool → R.C} {X'} (e : Tie X X') (s : ∀ i, Sb (X i)) :
    mix.has (fun i => R.deg (s i).obj) (R.deg (cut e s).obj * 1) := by
  rw [mul_one]
  change _ + _ = R.deg (e.hom.push ((s false).prod (s true))).obj
  rw [R.deg_push_of_monic e.hom_monic]
  let f := bip.map (s false).incl (s true).incl
  have hf : f.Monic := by
    rw [Mor.monic_iff_ker, ← Mor.pull_bot]
    unfold f
    rw [← Sb.prod_bot_bot, Sb.pull_map_prod, Mor.pull_bot, Mor.pull_bot,
      (s false).incl_monic.ker, (s true).incl_monic.ker, Sb.prod_bot_bot]
  have hr : f.range = (s false).prod (s true) := by
    unfold f
    rw [← Mor.push_top, ← Sb.prod_top_top, Sb.push_map_prod]
    simp
  rw [← hr, R.deg_range_of_monic hf, R.deg_bip]

theorem exact_warp : (warp P).Exact where
  deg {A A'} x := by
    change R.deg (A false).obj + R.deg (A true).obj = R.deg A'.obj * 1
    rw [mul_one, ← R.deg_iso x, R.deg_bip]
  neutral x h := ((h false).bip (h true)).of_iso x.symm
  aid x := by dsimp only [loom]; exact arr_aid _
  seq x y z f g := by dsimp only [loom]; exact arr_seq _ _ _ _ _
  add x y f g := by dsimp only [loom]; exact arr_add _ _ _ _
  reduce := by
    intro A B A' B' p a b x y f _
    dsimp only [loom]; exact lift_arr _ _ _ _
  zero := by
    intro A B A' B' p a b x y _
    dsimp only [loom]; exact arr_zero _ _
  loc_seq := by
    intro A B C A' B' C' p a b x y z f g _
    dsimp only [loom]; exact arr_seq _ _ _ _ _
  bot x := by dsimp only [warp]; exact cut_bot _
  top x := by dsimp only [warp]; exact cut_top _
  sup := by rintro _ _ _ _ _ _ _ rfl rfl; dsimp only [warp]; exact cut_sup _ _ _
  inf := by rintro _ _ _ _ _ _ _ rfl rfl; dsimp only [warp]; exact cut_inf _ _ _
  push := by
    rintro A B A' B' x y f r _ rfl
    dsimp only [loom] at x y
    change cut _ _ = (A'.map B' (arr x y f)).push _
    rw [fiber_arr]
    exact cut_push _ _ _ _
  pull := by
    rintro A B A' B' x y f r _ rfl
    dsimp only [loom] at x y
    change cut _ _ = (A'.map B' (arr x y f)).pull _
    rw [fiber_arr]
    exact cut_pull _ _ _ _
  rank := by rintro _ _ _ _ _ rfl; exact cut_rank _ _
  win_bot p _ _ _ _ := by dsimp only [warp]; exact cut_bot _
  win_top p _ _ _ _ := by dsimp only [warp]; exact cut_top _
  win_sup p _ _ _ _ := by dsimp only [warp]; exact cut_sup _
  win_inf p _ _ _ _ := by dsimp only [warp]; exact cut_inf _
  win_push p _ _ _ _ _ := by dsimp only [warp]; exact cut_push _ _
  win_pull p _ _ _ _ _ := by dsimp only [warp]; exact cut_pull _ _
  win_deg p _ _ _ _ := by dsimp only [warp]; exact cut_deg _

@[implicit_reducible]
def base (A : Bool → R.Bundle) :
    (loom P).ticket A ((A false).bip (A true)) := IsoA.refl _

lemma send_base (f : ∀ i, Mor (A i).obj (B i).obj) :
    (loom P).send (base P A) (base P B) f = bip.map (f false) (f true) := by
  change aid _ ≫ₐ _ ≫ₐ aid _ = _
  rw [Mor.aid_seq, Mor.seq_aid]

variable {P} in
@[implicit_reducible]
def route (t : Bool → ETape P L) : (loom P).Route t ((t false).bip (t true)) where
  mult := by
    change (t false).mult * 1 + (t true).mult * 1 = (t false).mult + (t true).mult
    simp
  slot _ _ := base P _
  tape _ := base P _
  ev := by intros; rw [send_base]; rfl
  res := by intros; rw [send_base]; rfl
  radT := by intros; rw [send_base]; rfl
  radS := by intros; rw [send_base]; rfl
  cross p B C w {a b} _ := by
    let F := P.reduce p a b
    change _ = (F.map (aid _) ≫ₐ (F.bipIso ..).hom) ≫ₐ
      _ ≫ₐ (F.bipIso ..).inv ≫ₐ F.map (aid _)
    rw [F.map_aid, F.map_aid, Mor.aid_seq, Mor.seq_aid]
    rfl

section

variable {C : Ac} [Abel C] {X Y : Bool → C} {X' Y' : C}

lemma cut_ker (e : Tie X X') (d : Tie Y Y') (f : ∀ i, Mor (X i) (Y i)) :
    cut e (fun i => (f i).ker) = (arr e d f).ker := by
  simpa only [cut_bot, Mor.pull_bot] using cut_pull e d f (fun _ => ⊥)

lemma cut_range (e : Tie X X') (d : Tie Y Y') (f : ∀ i, Mor (X i) (Y i)) :
    cut d (fun i => (f i).range) = (arr e d f).range := by
  simpa only [cut_top, Mor.push_top] using cut_push e d f (fun _ => ⊤)

end

lemma sat : (loom P).Sat := by
  intro A B A' B' x y f hf
  dsimp only [loom] at x y
  change (arr x y f).SatMono
  constructor
  · simp only [Mor.monic_iff_ker, ← cut_ker, fun i => Mor.monic_iff_ker.mp (hf i).monic,
      cut_bot]
  · let d : Tie (fun i => (f i).range.quot) _ := IsoA.refl _
    let g := arr y d (fun i => (f i).range.proj)
    have hb (i) := (hf i).bundle
    have he : (arr x y f).range = g.ker := by
      unfold g
      simp only [← cut_range, ← cut_ker, Sb.ker_proj]
    rw [he]
    exact Arith.IsBundle.of_iso g.quotKerIsoRange

theorem total : (warp P).Total where
  toExact := exact_warp P
  sat := sat P
  can A := ⟨_, ⟨base P A⟩⟩
  support := rfl
  maps _ _ := ⟨_,rfl⟩

lemma lift_natural (F G : AF R.C R.C) (f : AT F G) (x : Ticket A A') :
    arr (lift F x) (lift G x) (fun _ => f.app _) = f.app A'.obj := by
  unfold arr
  rw [← (lift F x).hom_isIso.cancel_left, IsoA.hom_inv_seq]
  unfold lift
  apply bip.ext_out <;> simp
  all_goals
    rw [show (G.iso x).hom = G.map _ from rfl, ← AF.map_seq,
      show (F.iso x).hom = F.map _ from rfl, ← f.natural, AF.map_seq, Mor.seq_assoc]

lemma lift_slide (p a b c d) (x : Ticket A A') :
    arr (lift (P.reduce p a b) x) (lift (P.reduce p c d) x)
      (fun _ => (P.place p).slide ..) = (P.place p).slide .. :=
  lift_natural (P.reduce p a b) (P.reduce p c d)
    ⟨(P.place p).slide a b c d, fun f => (wr_seq_wl f _).trans (wl_seq_wr ..).symm⟩ x

theorem slide : (warp P).Slide where
  win_pre p a b c x r _ _ := by
    rw [← lift_slide P p a b a c x]
    exact cut_pull (lift (P.reduce p a b) x) (lift (P.reduce p a c) x)
      (fun _ => (P.place p).slide ..) r
  win_suf p a b c x r _ _ := by
    rw [← lift_slide P p a c b c x]
    exact cut_push (lift (P.reduce p a c) x) (lift (P.reduce p b c) x)
      (fun _ => (P.place p).slide ..) r

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Double
