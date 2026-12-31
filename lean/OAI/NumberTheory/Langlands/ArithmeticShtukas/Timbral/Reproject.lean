module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Redisplay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.DoubleExpose

/-!
# Rehousing projectors

Ordinary glaze and compressed signed projectors are preserved literally
as passive arrows on fixed ambient wires. Compare through windows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open Filter
open scoped _root_.Topology Ac
open LatticeModifications LatticeModifications.Place Display
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} (t : Timbral m)

open Supply

variable (h : t.Valid) (x : Host l y) {b : Cabin} (j : b.Reindex x.2)

open Dust DoubleExpose
variable [QLinear B.N]

private abbrev readout (v : Size) := (t.here x).listen v
private abbrev replica (v : Size) :=
  (t.reframe h x j).toAF.seq (readout t (x.swap b) v)

variable {X Y Z : (t.here x).armor.B.N} (v : Size)

private theorem joint {f g : Mor X Y}
    (e : ∀ v, (readout t x v).map f = (readout t x v).map g) : f = g := by
  apply (t.here x).armor.joint
  intro v
  exact Depths.Aperture.faithful _ _ (e v)

private theorem up_range (f : Mor X Y) :
    (t.here x).widen v ((((t.here x).armor.eye v).eval.map f).range) =
      ((readout t x v).map f).range := by
  rw [Podium.widen, Cloud.widen_sb]
  exact (Depths.Aperture.exact _ _).sub_range _

private theorem re_range (f : Mor X Y) :
    (t.recast x j).sub (((readout t x v).map f).range) =
      ((replica t h x j v).map f).range :=
  ((t.recast x j).sub_range _).trans
    (congrArg _ ((t.recast_clear h x j).arr_centerTF _ _).symm)

private theorem re_ker (f : Mor X Y) :
    (t.recast x j).sub (((readout t x v).map f).ker) =
      ((replica t h x j v).map f).ker :=
  ((t.recast x j).sub_ker _).trans
    (congrArg _ ((t.recast_clear h x j).arr_centerTF _ _).symm)

theorem reframe_tensor {W : (t.here x).armor.B.N}
    (f : Mor X Y) (g : Mor Z W) :
    (t.reframe h x j).map (f ⊗ₐ g) =
      (t.reframe h x j).map f ⊗ₐ (t.reframe h x j).map g := by
  have a := (t.reframe h x j).mul_nat f g
  erw [reframe_mul, reframe_mul, Mor.seq_aid, Mor.aid_seq] at a
  exact a.symm

variable {g : Foundry B S} {s : g.Shop} {r : (t.script x).Record}

private abbrev film (s : g.Shop) (r : (t.script x).Record) := (t.costume s x).chart r

private abbrev copyFilm (s : g.Shop) (r : (t.script x).Record) :=
  film t (x.swap b) s (t.recore h x j r)

variable (hc : m.toPodium.Charter s) (hr : r.Sound)
include hc

private theorem shiny : (t.costume s x).Shiny s.glaze :=
  ((t.charter _ hc).key (t.issuer x)).shiny

include hr
variable {A : Badges}

private theorem split (ha : A ⊆ r.tray.badges) :
    ((film t x s r).base A).Split :=
  ((shiny t x hc).valid r hr).quotient.split ha

omit hr hc in
private theorem re_wire {U V : B.N.op} (a : Mor U V) :
    (replica t h x j v).map ((t.here x).wire.map a) =
      (readout t (x.swap b) v).map ((t.here (x.swap b)).wire.map a) :=
  congrArg (readout t (x.swap b) v).map (t.reframe_wire h x j a)

private theorem pos_range (ha : A ⊆ r.tray.badges) :
    ∃ U a, (s.glaze.pages r.tray A).mem (X := U) a ∧
      ((readout t x v).map ((film t x s r).base A).up).range =
        ((readout t x v).map ((t.here x).wire.map a)).range := by
  obtain ⟨_,_,n,e⟩ := (shiny t x hc).positive r A hr ha
  exact ⟨_,_,n,by erw [← up_range, ← up_range]; exact congrArg _ (e v)⟩

private def Related {α : Type} [LE α] (u v : α) := u ≤ v ∨ v ≤ u

private theorem inFlag (ha : A ⊆ r.tray.badges) :
    Related
      ((replica t h x j v).map ((film t x s r).base A).up).range
      ((readout t (x.swap b) v).map ((copyFilm t h x j s r).base A).up).range := by
  obtain ⟨_,a,n,e⟩ := pos_range t x v hc hr ha
  obtain ⟨_,b',m,f⟩ := pos_range t _ v hc (t.sound_recore h x j hr) ha
  erw [← re_range, e, re_range t h x j, re_wire, f]
  rcases (s.glaze.pages r.tray A).comparable n m with ⟨d,rfl⟩|⟨d,rfl⟩
  · left; rw [AF.map_seq, AF.map_seq]; exact Mor.range_seq_le ..
  · right; rw [AF.map_seq, AF.map_seq]; exact Mor.range_seq_le ..

theorem reframe_base_proj (ha : A ⊆ r.tray.badges) :
    (t.reframe h x j).map (((t.costume s x).chart r).base A).proj =
      (((t.costume s (x.swap b)).chart (t.recore h x j r)).base A).proj := by
  apply joint t (x.swap b)
  intro v
  let S := ((film t x s r).base A)
  let R := ((copyFilm t h x j s r).base A)
  let F := replica t h x j v
  let G := readout t (x.swap b) v
  have ss := moved (split t x hc hr ha) F
  have rr := moved (split t _ hc (t.sound_recore h x j hr) ha) G
  have k : (S.map F).down.ker = (R.map G).down.ker :=
    (re_ker t h x j v _).symm.trans (t.rehouse_note h x j v hc hr ha)
  refine (F.map_seq ..).trans (Eq.trans ?_ (G.map_seq ..).symm)
  rcases inFlag t h x j v hc hr ha with e | e
  · exact sync ss rr k.le e
  · exact (sync rr ss k.ge e).symm

variable {c : Cell Badge}

omit hr hc in
private theorem re_cable (i : Bits c.G) :
    (t.reframe h x j).map
      (cable (g.mill r.tray) (t.here x).wire c i) =
        cable (g.mill r.tray) (t.here (x.swap b)).wire c i := by
  unfold cable
  erw [AF.map_seq, reframe_wire_mul, reframe_wire]
  rfl

omit hr hc [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] in
private theorem send_proj
    {N P : Ac.{0}} (F : AF N P)
    {X Y : N} {α : Mor X X} {β : Mor Y Y} {k : Mor X Y}
    (e : k ≫ₐ β = α ≫ₐ k)
    {a : Mor (F X) (F X)} {b : Mor (F Y) (F Y)} {j : Mor (F X) (F Y)}
    (d : j ≫ₐ b = a ≫ₐ j)
    (left : F.map α = a) (key : F.map k = j) :
    j ≫ₐ F.map β = j ≫ₐ b := by
  rw [d, ← key, ← left, ← F.map_seq, e, F.map_seq]

omit hr hc in
private theorem send_wr {f : Mor X Y} {a}
    (e : (t.reframe h x j).map f = a) :
    (t.reframe h x j).map (f ▷ₐ Z) = a ▷ₐ (t.reframe h x j) Z := by
  erw [reframe_tensor, e, AF.map_aid]

theorem reframe_col_proj (ha : c.A ⊆ r.tray.badges) :
    (t.reframe h x j).map (((t.costume s x).chart r).col c).proj =
      (((t.costume s (x.swap b)).chart (t.recore h x j r)).col c).proj := by
  refine cable_ext (g.mill r.tray) (t.here (x.swap b)).wire c (fun i => ?_)
  exact send_proj (t.reframe h x j).toAF
    (cable_proj ((t.costume s x).chart r) c i)
    (cable_proj ((t.costume s (x.swap b)).chart (t.recore h x j r)) c i)
    (send_wr t h x j (t.reframe_base_proj h x j hc hr ha))
    (re_cable t h x j (r := r) (g := g) i)

private theorem neg_ker (ha : c.Fits r.tray.badges) :
    ∃ U a, (s.glaze.columns r.tray c).mem (X := U) a ∧
      ((readout t x v).map (DoubleExpose.slide (film t x s r) c).down).ker =
        ((readout t x v).map
          (((film t x s r).col c).proj ≫ₐ (t.here x).wire.map a)).ker := by
  obtain ⟨_,_,n,e⟩ := (shiny t x hc).negative r c hr ha
  refine ⟨_,_,n,?_⟩
  erw [slide_down, ← Podium.widen_ker, ← Podium.widen_ker]
  exact congrArg _ (e v)

private theorem re_col (ha : c.Fits r.tray.badges) :
    (replica t h x j v).map ((film t x s r).col c).proj =
      (readout t (x.swap b) v).map ((copyFilm t h x j s r).col c).proj :=
  congrArg (readout t (x.swap b) v).map (t.reframe_col_proj h x j hc hr ha.sub)

private theorem outFlag (ha : c.Fits r.tray.badges) :
    Related
      ((replica t h x j v).map (DoubleExpose.slide (film t x s r) c).down).ker
      ((readout t (x.swap b) v).map (DoubleExpose.slide (copyFilm t h x j s r) c).down).ker := by
  obtain ⟨_,a,n,e⟩ := neg_ker t x v hc hr ha
  obtain ⟨_,b',m,f⟩ := neg_ker t _ v hc (t.sound_recore h x j hr) ha
  erw [← re_ker, e, re_ker t h x j, AF.map_seq, re_col t h x j v hc hr ha, re_wire, f,
    AF.map_seq _ _ ((t.here (x.swap b)).wire.map b')]
  rcases (s.glaze.columns r.tray c).comparable n m with ⟨d,rfl⟩|⟨d,rfl⟩
  · right
    erw [AF.map_seq _ _ d, AF.map_seq _ _ ((t.here (x.swap b)).wire.map d),
      ← Mor.seq_assoc _ _ ((readout t (x.swap b) v).map ((t.here (x.swap b)).wire.map d))]
    exact Mor.ker_le_seq ..
  · left
    erw [AF.map_seq _ _ d, AF.map_seq _ _ ((t.here (x.swap b)).wire.map d),
      ← Mor.seq_assoc _ _ ((readout t (x.swap b) v).map ((t.here (x.swap b)).wire.map d))]
    exact Mor.ker_le_seq ..

theorem reframe_signed_proj (ha : c.Fits r.tray.badges) :
    (t.reframe h x j).map (DoubleExpose.slide ((t.costume s x).chart r) c).proj =
      (DoubleExpose.slide ((t.costume s (x.swap b)).chart (t.recore h x j r)) c).proj := by
  apply joint t (x.swap b)
  intro v
  let F := replica t h x j v
  let G := readout t (x.swap b) v
  have p := (shiny t x hc).valid r hr
  have q := (shiny t _ hc).valid _ (t.sound_recore h x j hr)
  have p' := p.quotient.split ha.sub
  have q' := q.quotient.split ha.sub
  have ss := moved (slide_split _ _ p' (p.splits ha)) F
  have rr := moved (slide_split _ _ q' (q.splits ha)) G
  have hi :=
    (slide_range _ _ F p' (p.splits ha)).trans
      ((congrArg₂ (· ⊓ ·)
        (congrArg Mor.range (re_col t h x j v hc hr ha))
        ((re_ker t h x j v (((t.costume s x).chart r).cob c)).symm.trans
          (t.rehouse_blip h x j v hc hr ha))).trans
        (slide_range _ _ G q' (q.splits ha)).symm)
  refine (F.map_seq ..).trans (Eq.trans ?_ (G.map_seq ..).symm)
  rcases outFlag t h x j v hc hr ha with e | e
  · exact sync ss rr e hi.le
  · exact (sync rr ss e hi.ge).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
