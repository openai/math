module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Atoll.Whirl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.Routes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Pace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack.Tide.HighTide
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RapidAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.Sharp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.SharpLat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.AddLat

/-!
# Two turns

Compose fixed operations (including window resizing) and turns,
with EW and sharp estimates, into calibrated tags at home.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer

open P4 OpenPort _root_.CategoryTheory CategoryTheory BSD.Bound Depth P3.Vol Log

variable {I J : Type} {B : Basin} {Y : Primary}

namespace Atoll

abbrev fixed {D : Atoll B} {x} {a b : D.Cell x}
    (r : D.Lit Y) (q : Expr (D.CellStep x) a b) :=
  (D.diagonal q).prism r

variable {D : I → Atoll B}

abbrev pale (s : Strip (ports D)) (x : I → ℝ) (i) :=
  (D i).shade (x i) (s.lo i) (s.hi i)

private lemma tide (s : Strip (ports D)) :
    Rack.Tide B.toContext (scale D) (fun i => (D i).d.giant)
      (fun i => (D i).c.paddle) (fun i => s.lo i) (fun i => s.hi i) where
  prime := size_huge (ports D)
  lo := s.lo.bound
  hi := s.hi.bound
  control := (control D).labels

private def rapid (s : Strip (ports D)) (x : I → ℝ) :
    Rack.Rapid (scale D) b₀ (pale s x) := by
  rw [← B.width]
  exact (tide s).rapid (fun i => (D i).dock _) (fun i _ => (spare_huge (D i).d).symm)

abbrev Trail {a b : Trials D} (q : ∀ i, Expr (D i).Step (a i) (b i)) :=
  Pond.Route (scale D) (scale D) 0 0 q

lemma glows {a b : Trials D} {q : ∀ i, Expr (D i).Step (a i) (b i)} (h : Trail q) :
    Button.Glows 0 0 0 (fun i => (D i).button (q i)) := by
  intro Y r
  exact .fixed ⟨((control D).sailsY (.refl _) (.refl _) r).route h,
    (((control D).comp Sigma.fst).sailsL (.refl _) (.refl _) Y
      (stations_height (ports D))).route (h.reindex Sigma.fst)⟩

lemma quiet {x : I → ℝ} {a b : ∀ i, (D i).Cell (x i)} {n : I → ℝ}
    (r : ∀ i, (D i).Lit Y) (q : ∀ i, Expr ((D i).CellStep (x i)) (a i) (b i))
    (h : Trail (fun i => (D i).raft (q i)))
    (p : ∀ {K : Type} (e : K → I), Lin (scale (D ∘ e)) (n ∘ e) →
      ∀ s : Strip (ports (D ∘ e)), SubQ (scale (D ∘ e))
        (fun j => (q (e j)).eval (pale s (x ∘ e) j).val)) :
    Static n (fun i => fixed (r i) (q i)) :=
  Button.fixed (firm h.source) (firm h.target)
    (fun i => (D i).diagonal (q i)) (glows h)
    ⟨fun e hn _ s => .raw (fun j => (D (e j)).reads _ _ _) (p e hn s)⟩ r

namespace Frill
variable {D : Atoll B} {a b : D.Test} (f : Frill a b)

lemma piece : (D.moor b f.clip.center).Clip (D.moor a rfl) f.s :=
  ⟨⟨⟨f.clip.sub, f.clip.center, f.clip.wind⟩, f.clip.face⟩,
    f.clip.sector, f.clip.plateau⟩

abbrev pushCmd :
    Expr (D.CellStep _) (D.moor a rfl) (D.moor b f.clip.center) :=
  .single (.inv _ f.piece)

abbrev pullCmd :
    Expr (D.CellStep _) (D.moor b f.clip.center) (D.moor a rfl) :=
  .single (.arr f.piece.le)

abbrev push (r : D.Lit Y) : Prism Y (Button.Diagonal.shade Y) D.d (D.stone a) (D.stone b) :=
  fixed r f.pushCmd

abbrev pull (r : D.Lit Y) : Prism Y (Button.Diagonal.shade Y) D.d (D.stone b) (D.stone a) :=
  fixed r f.pullCmd

lemma rollback (r : D.Lit Y) : RollsBack (f.push r) (f.pull r) :=
  Button.rollback (D.diagonal f.pushCmd) (D.diagonal f.pullCmd)
    (fun {Y} _ v => f.split (D.c.pmL_laws Y v)) r

end Frill

variable {a b : Trials D}

lemma moored (ha : Floats a) {x : I → ℝ} (h : ∀ i, (a i).center = x i) :
    Slice.Test.Fit (scale D) (fun i => (D i).moor (a i) (h i)) :=
  ⟨ha.card, ha.edges⟩

lemma trail_step (ha : Climbs a) (hb : Climbs b)
    (e : ∀ i, (D i).Step (a i) (b i)) (hs : ∀ i, (e i).Simple)
    (same : ∀ i, (a i).center = (b i).center) :
    Trail (fun i => .single (e i)) := by
  have r := Pond.Route.single (.refl _) e ha hb hs
  simp only [fun i => (e i).lo_same (same i), fun i => (e i).upper_same (same i)] at r
  exact r

lemma decor {n} (ha : Swims n a) (hb : Swims n b) (f : ∀ i, Frill (a i) (b i))
    (box : ∀ i, BoxSector (b i).face (b i).center (f i).s)
    (r : ∀ i, (D i).Lit Y) :
    Static n (fun i => (f i).push (r i)) ∧ Static n (fun i => (f i).pull (r i)) := by
  constructor
  · refine quiet r (fun i => (f i).pushCmd)
      (trail_step ha.climbs hb.climbs (fun i => (f i).enter) (fun i => (f i).rect)
        (fun i => (f i).clip.center.symm)) ?_
    intro K e hn s
    refine ((rapid (D:=D ∘ e) s (fun j => (a (e j)).center)).here.subQ_box_inv
      (moored (hb.floats e hn) (fun j => (f (e j)).clip.center))
      (moored (ha.floats e hn) (fun _ => rfl)) (fun j => (f (e j)).piece) (fun j => box (e j))).congr ?_
    intro j
    erw [Frill.pushCmd, Expr.eval_single]
    rfl
  · refine quiet r (fun i => (f i).pullCmd)
      (trail_step hb.climbs ha.climbs (fun i => (f i).leave)
        (fun _ => Pond.Step.simple_arr _) (fun i => (f i).clip.center)) ?_
    intro K e hn s
    refine ((rapid (D:=D ∘ e) s (fun j => (a (e j)).center)).here.subQ_arr
      (moored (hb.floats e hn) (fun j => (f (e j)).clip.center))
      (moored (ha.floats e hn) (fun _ => rfl)) (fun j => (f (e j)).piece.le)).congr ?_
    intro j
    erw [Frill.pullCmd, Expr.eval_single]
    rfl

end Atoll

namespace Dance

open Rope Long Atoll

abbrev Wheel := Unit × ℤˣ × Unit × ℤˣ × Unit

abbrev ink (Y : Primary) : Wheel → Shades Y :=
  let white := Button.Diagonal.shade Y
  let s := Y.obj.signature
  Prism.pair white (Prism.pair s (Prism.pair white (Prism.pair s white)))

section
variable (B) (d : Port) (n : ℤ) (i j : Center n) (t : d.Tags)

abbrev cell : (home B d).Test := (d.setting B).cell n i
abbrev basepoint := (home B d).stone (cell B d n i)
abbrev beat := (d.setting B).taste n i j t

lemma quality : (beat B d n i j t).Quality := (d.setting B).taste_quality ..

abbrev early := (beat B d n i j t).enter.lo + (beat B d n i j t).leave.lo
abbrev late := (beat B d n i j t).enter.upper + (beat B d n i j t).leave.upper

abbrev raw (r : Entry d.S Y) :
    Prism Y (ink Y) d (basepoint B d n i) (basepoint B d n j) :=
  let b := beat B d n i j t
  (fixed (D:=home B d) r b.pre).comp <|
  (((home B d).turning b.entrance).prism r).comp <|
  (fixed (D:=home B d) r b.middle).comp <|
  (((home B d).turning b.exit).prism r).comp (fixed (D:=home B d) r b.post)

lemma port (r : Entry d.S Y) :
    (raw B d n i j t r).coeff.port =
      (beat B d n i j t).expr.eval ((home B d).c.pmY ⟨Y, r⟩).val := by
  erw [Setting.Taste.expr, Expr.eval_comp, Expr.eval_comp, Expr.eval_comp, Expr.eval_comp]
  rfl

lemma sum_port (r : Entry d.S Y) :
    ∑ t, (raw B d n i j t r).coeff.port =
      ((d.setting B).whole n i j).eval ((home B d).c.pmY ⟨Y, r⟩).val := by
  refine Eq.trans ?_ ((d.setting B).eval_whole ((home B d).c.pmY ⟨Y, r⟩) n i j).symm
  refine Finset.sum_congr rfl ?_
  exact fun t _ => port B d n i j t r
end

abbrev bay (B : Basin) (d : I → Port) (k) := home B (d k)
abbrev settings (B : Basin) (d : I → Port) (k) := (d k).setting B
abbrev year (n : I → ℤ) (k) := (n k : ℝ)

variable (B) (d : I → Port) (n : I → ℤ) (hn : Poly (reach d) (year n))
  (i j : ∀ k, Center (n k)) (t : ∀ k, (d k).Tags)

abbrev beats (k) := beat B (d k) (n k) (i k) (j k) (t k)
abbrev fleet : Trials (bay B d) := fun k => cell B (d k) (n k) (i k)
lemma stock (k) : (settings B d k).Stock (n k) (fleet B d n i k) :=
  (settings B d k).cell_stock ..

include hn

private lemma guide : Setting.Guide (reach d) (reach d) (settings B d) n :=
  ⟨.refl _, .refl _, hn⟩

lemma swims {a : Trials (bay B d)} (h : ∀ k, (settings B d k).Stock (n k) (a k)) :
    Swims (year n) a :=
  ⟨(guide B d n hn).control h,
    fun e hn => Setting.stock_fit (n:=n ∘ e) (settings B (d ∘ e)) hn (.refl _) (fun _ => h _)⟩

lemma floats : Swims (year n) (fleet B d n i) :=
  swims B d n hn (stock B d n i)

variable (r : ∀ k, Entry (d k).S Y)

lemma maneuver {a b : Trials (bay B d)} (h : ∀ k, a k ≤ b k)
    (q : ∀ k, (settings B d k).Turn (n k) (.arr (h k))) :
    Tone (year n) (lower h) (upper h) 0.5
      (fun k => ((bay B d k).turning (h k)).prism (r k)) :=
  tape h (fun k => (q k).change)
    (swims B d n hn (fun k => (q k).src))
    (swims B d n hn (fun k => (q k).dst)) (by norm_num) r

lemma tape :
    Tone (year n)
      (fun k => early B (d k) (n k) (i k) (j k) (t k))
      (fun k => late B (d k) (n k) (i k) (j k) (t k)) 1
      (fun k => raw B (d k) (n k) (i k) (j k) (t k) (r k)) := by
  let p := beats B d n i j t
  have q (k) : (p k).Quality := quality ..
  have enter := maneuver B d n hn r (fun k => (p k).entrance) (fun k => (q k).enter)
  have leave := maneuver B d n hn r (fun k => (p k).exit) (fun k => (q k).leave)
  have g := guide B d n hn
  have pre := quiet (D:=bay B d) (n:=year n) r (fun k => (p k).pre)
    (g.pre q) (fun e he s =>
      Setting.subQ_pre (n:=n ∘ e) (settings B (d ∘ e)) he
        (fun _ => i _) (fun _ => j _) (fun _ => t _) (rapid s _))
  have middle := quiet (D:=bay B d) (n:=year n) r (fun k => (p k).middle)
    (g.middle q) (fun e he s =>
      Setting.subQ_middle (n:=n ∘ e) (settings B (d ∘ e)) he
        (fun _ => i _) (fun _ => j _) (fun _ => t _) (rapid s _))
  have post := quiet (D:=bay B d) (n:=year n) r (fun k => (p k).post)
    (g.post q) (fun e he s =>
      Setting.subQ_post (n:=n ∘ e) (settings B (d ∘ e)) he
        (fun _ => i _) (fun _ => j _) (fun _ => t _) (rapid s _))
  rw [show (1:ℝ) = 0.5 + 0.5 by norm_num]
  exact .pre pre (enter.comp (.pre middle (leave.post post)))

end Dance
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
