module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Theater
public import OAI.NumberTheory.Langlands.Low.Door.Knob
public import OAI.NumberTheory.Langlands.UFrame.UltraDiag
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Rig.Ambient
import OAI.NumberTheory.Langlands.WireSys.Amplifier.AmpTransfer

/-!
# Scene knob

The knob of the actors. We obtain it by ambient readings: every free
actor cut reads as a family of free cuts, and decoding commutes with
reading because the decoder is static. Amplifier identities and dances
are inherited through this reading.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Scene
open scoped Ac
open Display Low

variable [Wires.ExtensionKit.{0,0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable {I L : Type} {B : Cloud} [B.Central] {D : DiskChart} {V : UFrame L}
variable {S : Slots B D V} {a : Band D} {U : UFrame I}
variable {R : Rig S a U} {P : Pod B D}
variable {r : Stage B} (T : Scene R r)

variable {K : Ac.{0}} [Tensor K] {G : TFun K B.N}
variable {H : Store.{0}} {J : ChartBook H} {M : PackOn J K}

variable {d : ℝ}

local notation "Diag" => G.seq (U.bconst B)
open WireSys
local notation "Here" hd => WireSys.pull (Sub.sys (r.door.sub hd)) G
local notation "There" hd => WireSys.pull (Sub.sys (T.act.door.sub hd)) (Diag)
local notation "Open" hd => Emb.pull (T.act.door.openEmb hd) (Diag)
local notation "Pool" hd => WireSys.pull (Porthole.sys (R.actor.R.port hd)) (Diag)

variable (k : r.door.Knob G M)

private theorem raw (hf : r.Full) (hd : 0 < d) {X} (p : (There hd).pred X) :
    ∃ x : I × D.Pt → (Here hd).pred X,
      R.Print (X := G X) ((Open hd) p) (fun j => (k.amp hd).base (x j)) := by
  obtain ⟨y, hy⟩ := T.double.onto p.val
  refine ⟨fun j => ⟨y j, hf hd (y j)⟩, ?_⟩
  rw [k.base hd]
  exact (T.double_pair hd y _).mp (by rw [hy]; exact T.act.door.pair_openEmb hd p)

variable {k}

private theorem dec
    (h : R.Holds P) {i : J.Chart} {X f} (hf : k.Decoder i X f)
    (hd : 0 < d) (p : (There hd).pred (M.bat i ⊗ₒ X))
    (x : I × D.Pt → (Here hd).pred (M.bat i ⊗ₒ X))
    (hx : R.Print (X := G _) ((Open hd) p) (fun j => (k.amp hd).base (x j))) :
    R.Print ((R.actor.W.coeff (R.dial f) d).push ((Open hd) p))
      (fun j => (k.amp hd).close i (x j)) := by
  rw [k.base hd] at hx
  exact (hx.dial h f).change
    (Filter.Eventually.of_forall fun j => (hf.decode hd (x j)).symm)

private theorem print_map (hd : 0 < d) {X Y} (f : Mor X Y)
    (p : (There hd).pred X)
    (x : I × D.Pt → (Here hd).pred X)
    (hx : R.Print (X := G X) ((Open hd) p) (fun j => (k.amp hd).base (x j))) :
    R.Print (X := G Y) ((Open hd) ((There hd).map f p))
      (fun j => (k.amp hd).base ((Here hd).map f (x j))) := by
  rw [R.print_iff hd G] at hx ⊢
  simp only [RawPP.Hom.app_map, hx, RankUL.cls_map]

theorem exists_amp (h : R.Holds P) (hf : r.Full) (hk : k.Firm) (hd : 0 < d) :
    ∃ A : (There hd).Amplifier M (Pool hd),
      A.base = (Open hd) ∧
      (∀ {X} i f, k.Decoder i X f → ∀ p,
        A.close i (X := X) p = (R.actor.W.coeff (R.dial f) d).push ((Open hd) p)) ∧
      A.Dances (k.ρ.seq (U.diagStore B.S))
        (fun X => (R.actor.R.controller d).storage ((Diag) X)) := by
  choose f hdec using hk
  obtain ⟨A,hA,close⟩ := (k.amp hd).transfer
    (Rig.ambientUL B a U hd G) (R.ambientEmb hd G) (Open hd)
    (fun i {X} p => (R.actor.W.coeff (R.dial (f i X)) d).push ((Open hd) p))
    (T.raw k hf hd)
    (fun i => T.dec h (hdec i _) hd)
  have tr {X} i (p : (There hd).pred (M.bat i ⊗ₒ X))
      (x : I × D.Pt → (Here hd).pred (M.bat i ⊗ₒ X))
      (hx : R.Print (X := G _) ((Open hd) p) (fun j => (k.amp hd).base (x j))) :
      R.Print (X := G X) (A.close i p) (fun j => (k.amp hd).close i (x j)) := by
    rw [close]
    exact T.dec h (hdec i X) hd p x hx
  refine ⟨A, hA, ?_, ?_⟩
  · intro X i g hg p
    obtain ⟨x,hx⟩ := T.raw k hf hd p
    exact (tr i p x hx).unique (T.dec h hg hd p x hx)
  · constructor
    · intro X i p
      obtain ⟨x,hx⟩ := T.raw k hf hd p
      exact (tr i p x hx).supports h (fun _ => k.ρ.region (J.loc i))
        (Filter.Eventually.of_forall fun j => (k.dances hd).support i (x j))
    · intro m i j hm X p
      obtain ⟨x,hx⟩ := T.raw k hf hd p
      have h1 := (tr i p x hx).move h (fun _ => k.ρ.move m)
      have h2 := tr j (M.relocate _ hm p) (fun t => M.relocate _ hm (x t))
        (T.print_map hd ((M.ren hm).hom ▷ₐ X) p x hx)
      exact (h1.change (Filter.Eventually.of_forall fun t =>
        (k.dances hd).equiv hm (x t))).unique h2

/-- Scene knob. The store map is the given one followed by the diagonal. -/
def knob (h : R.Holds P) (hf : r.Full) (hk : k.Firm) :
    T.act.door.Knob (Diag) M where
  ρ := k.ρ.seq (U.diagStore B.S)
  amp hd := (T.exists_amp h hf hk hd).choose
  dances hd := (T.exists_amp h hf hk hd).choose_spec.2.2
  base hd := (T.exists_amp h hf hk hd).choose_spec.1

theorem knob_decoder (h : R.Holds P) (hf : r.Full) (hk : k.Firm)
    {i X f} (hdec : k.Decoder i X f) :
    (T.knob h hf hk).Decoder i X (R.dial f) where
  inv := by
    obtain ⟨g,hg,hg'⟩ := hdec.inv
    refine ⟨R.dial g, ?_, ?_⟩
    · unfold Rig.dial
      erw [← R.static.mat_seq, ← (U.bdiag B).mat_seq, hg,
        (U.bdiag B).mat_aid, R.static.mat_aid]
      rfl
    · unfold Rig.dial
      erw [← R.static.mat_seq, ← (U.bdiag B).mat_seq, hg',
        (U.bdiag B).mat_aid, R.static.mat_aid]
      rfl
  decode hd p := (T.exists_amp h hf hk hd).choose_spec.2.1 i f hdec p

theorem knob_firm (h : R.Holds P) (hf : r.Full) (hk : k.Firm) :
    (T.knob h hf hk).Firm := by
  intro i X
  obtain ⟨_,hdec⟩ := hk i X
  exact ⟨_,T.knob_decoder h hf hk hdec⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Scene
