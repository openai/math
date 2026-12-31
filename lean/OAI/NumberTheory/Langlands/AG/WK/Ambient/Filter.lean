module

public import OAI.NumberTheory.Langlands.AG.WK.Ambient.Small
import OAI.NumberTheory.Langlands.AG.Locally
import OAI.NumberTheory.Langlands.AG.EtaleAtlas
import OAI.NumberTheory.Langlands.AG.StalkDefs
import Mathlib.RingTheory.Support
import Mathlib.RingTheory.Finiteness.Ideal

/-! # Ideal multiplication step and nilpotence
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Mesh
variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {s : Set X.Pt}

namespace WK.Ambient
open EG
variable {W : Space k} {H : GD W} {u : W ⟶ X} {i : H.Map G u}
variable {A B : CommAlgCat.{0} k}
variable (h : Ambient i s)

variable {V : MD G.net}

private lemma near {φ : A ⟶ B} (hf : (ring φ).Flat) {x : G.net.pt A} {y : G.net.pt B}
    (a : G.net.arr φ x y) (q : PrimeSpectrum B)
    (w : V.Wet) (v : V.obj x) (e : V.map a v = 0) : NearZero (primeMap φ q) v :=
  (w a hf).nearZero hf (.of_eq_zero q e)

lemma nilpotent (m : Ok G s V) (x : G.net.pt A) :
    ∃ n : ℕ, h.I x.val ^ n ≤ Module.annihilator A (V.obj x) := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (h.fg x.val)
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun J ⟨b,t⟩ => ?_
  have := m.fp x
  let p : PrimeSpectrum A := ⟨J,t⟩
  obtain ⟨v,n⟩ := Module.mem_support_iff_exists_annihilator (p := p) |>.mp
    (Module.mem_support_iff_of_finite.mpr b)
  apply (h.point_iff _ p).mp
  by_contra a
  have hf : (ring (toAt p)).Flat := flat_toLoc _
  let y : G.net.pt (atAlg p) := ⟨X.map (toAt p) x.val, by
    rw [ofPoint_map]; exact (show Flat _ from locally_spec.mpr hf).comp x.property⟩
  have z := m.supp y (by dsimp [y]; rwa [point_map,primeMap_toAt_closed])
  obtain ⟨r,d,e⟩ := near hf (x := x) (y := y) (G.step rfl)
    (IsLocalRing.closedPoint _) m.wet v (z.elim ..)
  rw [primeMap_toAt_closed] at d
  exact d (n ((Submodule.mem_annihilator_span_singleton ..).mpr e))

lemma vanish_of (x : G.net.pt A) (hx : FpqcSurj (ofPoint x.val)) (w : V.Wet)
    (e : ∀ v : V.obj x, v = 0) : V.Vanish := by
  intro B y v
  obtain ⟨C,f,g,hf,hg,s,t⟩ := exists_flat_common x.property hx y.property
  let z : G.net.pt C := ⟨X.map g y.val, by
    rw [ofPoint_map]; exact (show Flat _ from locally_spec.mpr hg).comp y.property⟩
  have u (c : V.obj z) : c = 0 := by
    induction c using (w (x := x) (y := z) (G.step t) hf).inductionOn with
    | mem m => rw [e m,map_zero]
    | add _ _ a b => rw [a,b,add_zero]
    | smul _ _ a => rw [a,smul_zero]
  refine eq_zero_of_near (A := B) fun p => ?_
  obtain ⟨q,rfl⟩ := s p
  exact near (φ := g) hg (x := y) (y := z) (G.step rfl) q w v (u _)

def piece (h : Ambient i s) (V : MD G.net) (x : G.net.pt A) : Submodule A (V.obj x) :=
  h.I x.val • ⊤


lemma piece_closed {φ : A ⟶ B} {x : G.net.pt A} {y : G.net.pt B}
    (a : G.net.arr φ x y) :
    h.piece V x ≤ (h.piece V y).comap (V.map a) := by
  apply Submodule.smul_le.mpr
  intro r b m _
  rw [Submodule.mem_comap,LinearMap.map_smulₛₗ,piece,← h.map_I a]
  exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ b) trivial

lemma piece_span {φ : A ⟶ B} {x : G.net.pt A} {y : G.net.pt B}
    (a : G.net.arr φ x y) (bc : IsBC (V.map a)) :
    h.piece V y ≤ spanMap (V.map a) (h.piece V x) := by
  refine Submodule.smul_le.mpr fun r b m t₀ => ?_
  clear t₀
  let p := spanMap (V.map a) (h.piece V x)
  have small (t : A) (bt : t ∈ h.I x.val) : ring φ t • m ∈ p := by
    induction m using bc.inductionOn with
    | mem v =>
      rw [← LinearMap.map_smulₛₗ]
      exact mem_spanMap (Submodule.smul_mem_smul bt trivial)
    | add _ _ c d => rw [smul_add]; exact p.add_mem c d
    | smul _ _ c => rw [smul_comm]; exact p.smul_mem _ c
  have z : h.I y.val ≤ p.comap (LinearMap.toSpanSingleton B _ m) := by
    rw [← h.map_I a]
    exact Ideal.map_le_iff_le_comap.mpr small
  exact z b

def nextMD (h : Ambient i s) (V : MD G.net) : MD G.net where
  obj x := ModuleCat.of _ (h.piece V x)
  map a := (V.map a).restrict (fun _ t => h.piece_closed a t)
  comp _ _ _ := Subtype.ext (V.comp ..)

def quotient (h : Ambient i s) (V : MD G.net) : MD G.net where
  obj x := ModuleCat.of _ (_ ⧸ h.piece V x)
  map a := Submodule.mapQ _ _ _ (h.piece_closed a)
  comp := by
    intro _ _ _ _ _ x _ _ a b v
    obtain ⟨v,rfl⟩ := (h.piece V x).mkQ_surjective v
    exact congrArg ((h.piece V _).mkQ) (V.comp a b v)

lemma short (V : MD G.net) : MD.SES (h.nextMD V) V (h.quotient V) :=
  ⟨{ app x := (h.piece V x).subtype, nat _ _ := rfl },
    { app x := (h.piece V x).mkQ, nat _ _ := rfl },
    fun _ x => ⟨Subtype.val_injective,exactQ _,(h.piece V x).mkQ_surjective⟩⟩


lemma next_ok (x : G.net.pt A) (d : Detect x) (c : Coherent A) (m : Ok G s V) :
    Ok G s (h.nextMD V) := by
  have w : (h.nextMD V).Wet := by
    intro _ _ _ _ _ a e
    exact restrictBC (m.wet a e) e (h.piece_closed a) (h.piece_span a (m.wet a e))
  have := m.fp x
  exact ⟨w,d w (c this _ (Submodule.FG.smul (h.fg _) (Module.Finite.fg_top))),
    fun _ _ y t => ⟨fun _ _ => Subtype.ext ((m.supp y t).elim ..)⟩⟩

lemma quotient_small (m : Ok G s V) (n : Ok G s (h.nextMD V)) :
    h.Small (h.quotient V) := by
  refine ⟨right_ok (h.short V) n m, ?_⟩
  intro A x r t v
  obtain ⟨v,rfl⟩ := (h.piece V x).mkQ_surjective v
  exact (map_smul (h.piece V x).mkQ r v).symm.trans
    ((Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul t trivial))

lemma dev_induction (x : G.net.pt A) (hx : FpqcSurj (ofPoint x.val)) (d : Detect x) (c : Coherent A)
    (P : MD G.net → Prop)
    (small : ∀ V, h.Small V → P V)
    (step : ∀ L V T, MD.SES L V T → Ok G s L → Ok G s V → h.Small T → P L → P V)
    (m : Ok G s V) : P V := by
  obtain ⟨n,t⟩ := h.nilpotent m x
  induction n generalizing V with
  | zero =>
    refine small _ (h.replete_small.vanish (vanish_of x hx m.wet fun v =>
      (one_smul A v).symm.trans (Module.mem_annihilator.mp (t ?_) v)))
    rw [pow_zero,Ideal.one_eq_top]
    trivial
  | succ n ih =>
    have a := h.next_ok x d c m
    refine step _ _ _ (h.short _) a m (h.quotient_small m a) (ih a ?_)
    rw [pow_succ] at t
    intro r b
    refine Module.mem_annihilator.mpr ?_
    rintro ⟨v,hv⟩
    apply Subtype.ext
    change r • v = 0
    refine Submodule.smul_induction_on hv (fun s e v _ => ?_)
      (fun _ _ e f => by rw [smul_add,e,f,add_zero])
    rw [smul_smul]
    exact Module.mem_annihilator.mp (t (Ideal.mul_mem_mul b e)) v

end WK.Ambient

end OAI.NumberTheory.Langlands.AG
