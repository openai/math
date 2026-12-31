module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Pledge
public import OAI.NumberTheory.Langlands.LatticeModifications.Hue

/-!
# Through the eye: fee grade reindexing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

namespace Origin

open Anchor _root_.Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
variable (z : Origin l a) (f : Pose l) (x : ℕ)

variable {t t' : Terrain l (fun _ => a)} {w : Sigils}

lemma signet_congr
    (hc : ∀ c ∈ w.forget.face, t.colors c = t'.colors c)
    (hs : ∀ c ∈ w.forget.face, t.side c = t'.side c)
    (hv : t.venue = t'.venue) :
    z.signet f x t w = z.signet f x t' w := by
  rcases t with ⟨_,_,v⟩
  rcases t' with ⟨_,_,v'⟩
  obtain rfl : v = v' := hv
  unfold signet Terrain.signet
  exact congrArg (fun d => _root_.OAI.NumberTheory.Langlands.LatticeModifications.Query.pick d w.serial)
    (Terrain.wax_congr o v hc hs _ _ _)

lemma miss_nonneg (t) (w) (p) : 0 ≤ z.miss f x t w p :=
  div_nonneg (rdist_nonneg _ _) (t.unit_pos _ _).le

lemma miss_le (t) (w) (p q) : z.miss f x t w p ≤
    rdist p q / t.unit B.gears w + z.miss f x t w q := by
  rw [miss, miss, ← add_div]
  exact div_le_div_of_nonneg_right (rdist_triangle _ _ _) (t.unit_pos _ _).le

lemma miss_congr {w' : Sigils} {p : o.Cuts S w} {p' : o.Cuts S w'}
    (hw : w = w')
    (hc : ∀ c ∈ w.forget.face, t.colors c = t'.colors c)
    (hs : ∀ c ∈ w.forget.face, t.side c = t'.side c)
    (hv : t.venue = t'.venue)
    (hp : HEq p p') :
    z.miss f x t w p = z.miss f x t' w' p' := by
  subst w'
  obtain rfl := eq_of_heq hp
  rw [miss, miss, signet_congr z f x hc hs hv, Terrain.unit_congr hc _]


lemma pledge_congr_notice {W : WireSys B.N}
    {m n : Mission W o l (fun _ => a)}
    (h : z.notice f x m w = z.notice f x n w) :
    z.pledge f x m w = z.pledge f x n w := by
  unfold pledge double Notary.twin Notary.stamp
  simp only [ite_self, h]

lemma pledge_congr {W : WireSys B.N} (m : Mission W o l (fun _ => a))
    {C : m.I → Supply.Col → S.clock.Color}
    {d : m.I → Supply.Col → Bool}
    (hc : ∀ i, ∀ c ∈ w.forget.face, C i c = (m.terrain i).colors c)
    (hs : ∀ i, ∀ c ∈ w.forget.face, d i c = (m.terrain i).side c) :
    z.pledge f x
        {m with terrain := fun i => {m.terrain i with colors := C i, side := d i}} w =
      z.pledge f x m w :=
  pledge_congr_notice _ _ _ (Mission.wax_congr m hc hs _ _ _)

variable {z f x}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {W : I → WireSys B.N} {W' : J → WireSys B.N}
variable {r : Mission.Run W o l (fun _ => a)} {s : Mission.Run W' o l (fun _ => a)}


lemma Grade.reindex {w : I → Sigils} {w' : J → Sigils}
    {p : ∀ i, B.Cuts S (W i) (w i)} {p' : ∀ j, B.Cuts S (W' j) (w' j)}
    (h : z.Grade f x r U w p)
    (g : (s.during V).Reindex (r.during U))
    (y : s.Actual w')
    (he : ∀ᶠ j in (s.during V).f,
      w (g j).1 = w' j.1 ∧
      (∀ c ∈ (w (g j).1).forget.face, (r.site (g j)).colors c = (s.site j).colors c) ∧
      (∀ c ∈ (w (g j).1).forget.face, (r.site (g j)).side c = (s.site j).side c) ∧
      (r.site (g j)).venue = (s.site j).venue ∧
      HEq (r.lifted p (g j)) (y j))
    (hp : Tendsto (fun j => rdist (s.lifted p' j) (y j) / (s.site j).unit B.gears (w' j.1))
      (s.during V).f (𝓝 0)) :
    z.Grade f x s V w' p' := by
  have hy : Tendsto (fun j => z.miss f x (s.site j) (w' j.1) (y j)) _ (𝓝 0) :=
    (Tendsto.comp h g.tendsto).congr'
      (he.mono fun j hj => miss_congr z f x hj.1 hj.2.1 hj.2.2.1 hj.2.2.2.1 hj.2.2.2.2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (zero_add (0 : ℝ) ▸ hp.add hy) (fun _ => miss_nonneg ..) (fun _ => miss_le ..)

end Origin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
