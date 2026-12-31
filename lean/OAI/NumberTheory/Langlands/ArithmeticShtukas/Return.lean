module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Root
public import OAI.NumberTheory.Langlands.WireSys.Over
public import OAI.NumberTheory.Langlands.Low.Door.Tunnel.TunnelGeneric
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Reindex
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Generic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Host.Loft
import OAI.CategoryTheory.Langlands.SaturatedDown

/-!
# Rehousing along cabin reindex
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open Filter
open scoped _root_.Topology Ac

open LatticeModifications LatticeModifications.Place Display
variable [Wires.ExtensionKit.{0,0}]
variable [GenericKit.{0}]
variable {B : Backdrop}

section
variable {d b : Podium B}

def spiral (t : Low.Door.Tunnel d.R.door b.R.door) :
    d.R.door.genSub.sys.EmbOver t.e.F b.R.door.genSub.sys where
  app p := ⟨t.genWash p.1, t.genOn_genWash p.2⟩
  app_top := b.R.door.genSub.incl.injective (t.genWash_top _)
  app_bot := b.R.door.genSub.incl.injective (t.genWash_bot _)
  app_sup p q := b.R.door.genSub.incl.injective (t.genWash_sup p.2 q.2)
  app_inf p q := b.R.door.genSub.incl.injective (t.genWash_inf p.2 q.2)
  app_map f p := b.R.door.genSub.incl.injective (t.genWash_push p.2 f)
  app_pre f p := b.R.door.genSub.incl.injective (t.genWash_pull p.2 f)
  app_cyl Y _ p := b.R.door.genSub.incl.injective (t.genWash_cyl p.2 Y)
  rk_app p := congrArg (· / 1) (t.rk_genWash p.2)

end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable [Serre.Available.{0}] [Brew] [Blend]
variable {m : Actual B p} (t : Timbral m)


variable (h : t.Valid) (a : Band (chart p)) {c b : Cabin} (j : b.Reindex c)

abbrev tunnel := (t.theater a).incl (h.valid a) j

lemma tunnel_mul (X Y : B.N) :
    (((t.root a c).emb.seq (t.tunnel h a j).e.F).mul X Y).hom =
      ((t.root a b).emb.mul X Y).hom := by
  exact Mor.aid_seq ((t.root a b).emb.mul X Y).hom

def stockroom : (t.root a c).w.Emb (t.root a b).w :=
  let s := (WireSys.pullEmb _ (t.root a c).emb).seq
    (spiral (d := t.root a c) (b := t.root a b) (t.tunnel h a j))
  { toHom := s.toEmb.toHom
    rk_app p := s.rk_app p
    app_cyl Y X p := (s.app_cyl Y p).trans (by rw [t.tunnel_mul]; rfl) }


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Host
open LatticeModifications
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}

/-- Replacement cabin. -/
abbrev swap (x : Host l y) (b : Cabin) : Host l y := (x.1, b)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Host

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open CategoryTheory.Langlands
open LatticeModifications LatticeModifications.Place Display
variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}] {B : Backdrop}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable [Serre.Available.{0}] [Brew] [Blend]
variable {m : Actual B p} (t : Timbral m)


variable (h : t.Valid) (x : Host l y) {b : Cabin} (j : b.Reindex x.2)

/-- Issuer embedding. -/
abbrev rehouse : (t.sys x).Emb (t.sys (Host.swap x b)) := t.stockroom h x.1.a j

theorem rehouse_genRed {X} (p : (t.sys x).pred X) {e : ℝ} (he : 0 < e) :
    genRed e (t.rehouse h x j p).val = (t.tunnel h x.1.a j).wash he (genRed e p.val) :=
  (t.tunnel h x.1.a j).genRed_genWash p.2 e he


variable {X : B.N}

abbrev floorAt {e} (k : x.Above → Sb (win e (m.cast X))) :
    Sb (win e ((t.here x).cast X)) :=
  (t.scene _ _).double.stitch k

abbrev loftAt (k : x.Above → m.outpost.sys.pred X) : (t.here x).ambient.pred X :=
  (t.scene _ _).double.genStitch k

theorem rehouse_floor (p : (t.sys x).pred X)
    {e : ℝ} {k : x.Above → Sb (win e (m.cast X))}
    (r : genRed e p.val = t.floorAt x k) :
    genRed e (t.rehouse h x j p).val =
      t.floorAt (Host.swap x b) (fun z => k (j z.1, z.2)) := by
  rcases lt_or_ge 0 e with w|w
  · rw [t.rehouse_genRed h x j p w, r]
    have seen : (t.here x).R.door.On w (t.floorAt x k) := r ▸ p.2 e w
    exact (t.theater x.1.a).incl_stitch (X := (t.here x).emb X)
      (h.valid _) j w k seen
  · exact sb_win_nonpos w ..

theorem rehouse_loft (p : (t.sys x).pred X)
    {k : x.Above → m.outpost.sys.pred X}
    (r : p.val = t.loftAt x k) :
    (t.rehouse h x j p).val =
      t.loftAt (Host.swap x b) (fun z => k (j z.1, z.2)) := by
  refine (t.scene _ _).double.eq_genStitch _ fun e _ =>
    t.rehouse_floor h x j p (k := fun z => genRed e (k z)) ?_
  rw [r]
  exact (t.scene _ _).double.genRed_genStitch _ _


theorem sys_ext {p q : (t.sys x).pred X}
    (r : ∀ e, genRed e p.val = genRed e q.val) : p = q :=
  (t.here x).openW.injective <| (genRedIso _).injective <|
    Subtype.ext (funext fun e => by erw [genRedIso_apply, genRedIso_apply]; exact r e)

theorem floor_onto (p : (t.sys x).pred X) (e : ℝ) :
    ∃ k, genRed e p.val = t.floorAt x k :=
  ((t.scene x.1.a x.2).double.onto (genRed e p.val)).imp fun _ => Eq.symm

theorem rehouse_id (p : (t.sys x).pred X) :
    t.rehouse h x (.id _) p = p := by
  refine t.sys_ext x fun e => ?_
  obtain ⟨k,r⟩ := t.floor_onto x p e
  exact (t.rehouse_floor h x (.id _) p r).trans r.symm

theorem rehouse_comp {c : Cabin} (l : c.Reindex b) (p : (t.sys x).pred X) :
    t.rehouse h x (j.comp l) p = t.rehouse h (Host.swap x b) l (t.rehouse h x j p) := by
  refine t.sys_ext _ fun e => ?_
  obtain ⟨k,r⟩ := t.floor_onto x p e
  exact (t.rehouse_floor h _ (j.comp l) p r).trans
    (t.rehouse_floor h (Host.swap x b) l _ (t.rehouse_floor h x j p r)).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

