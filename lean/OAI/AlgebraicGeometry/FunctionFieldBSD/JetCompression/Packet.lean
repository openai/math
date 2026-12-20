module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.Boundary
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GabberTheorem.Statement
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.HasClass
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension

/-!
# Transporting a label to a packet of carriers

## Objective

For a label α, muted by a fixed scalar as prescribed in the deformation,
produce simultaneously carriers for all its multiples, all in the same
deformation, such that at each Hermitian endpoint each label passes the
lattice admissibility test.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.DeformationData

open Carrier Endpoint

variable {k : Type} [Field k] {d n : ℕ} {U : Panel k d} {D : DeformationData U}

structure Packet (D : DeformationData U) (n : ℕ) where
  n_pos : 0 < n
  prime_to : Nat.Coprime (ringChar k) n
  L : Dilation k d
  T : L.Travel D.A D.path D.cost
  r : ℕ
  pos : 0 < r
  G : Fin n → L.X.TB (Fin r)
  pointed : ∀ i, L.F.PointedTB (G i)
  g : Fin n → L.X.Gerb
  charge : ∀ i, (G i).Charge (g i)
  killed : ∀ i, (g i) ^ n = 1
  admissible : ∀ i s, Admissible D.S D.line n ((T.σ s).fiber.gerbMap (g i))

abbrev Packet.GU (B : D.Packet n) (i : Fin n) :=
  (B.T.φ.onFiber (B.G i)).pull D.ν

variable (z : KummerRoot.On n (Sp k))
  (suff : D.Sufficient n)

private lemma relabel {X Y : Scheme.{0}} {F : BFlag X} {F' : BFlag Y}
    {π : X ⟶ Sp k} {π' : Y ⟶ Sp k} {f : Y ⟶ X}
    (hf : F.pull f = F') (he : f ≫ π = π') {g : X.Gerb}
    {x : F.pair.H (ZMod n) 2} {a : ℕ} (h : g.HasPairClass (z.pull π) (a • x)) :
    (f.gerbMap g).HasPairClass (z.pull π')
      (a • (BFlag.mapPair hf).pull (ZMod n) 2 x) := by
  rw [← he, KummerRoot.pull_comp, ← map_nsmul]
  exact h.pull (BFlag.mapPair hf)

private lemma eval_sp {P : Panel k d} {R : P.Path} {L : Dilation k d} (E : L.Eval R) :
    E.fiber ≫ L.π ≫ L.β = P.π := by
  rw [E.square.w_assoc, E.b_β, Category.comp_id]

include suff

private lemma passes {x : D.S.F.pair.H (ZMod n) 2}
    {g : D.S.X.Gerb} (h : g.HasPairClass (z.pull D.S.π) (D.scalar • x)) :
    Admissible D.S D.line n g := by
  refine ⟨h.killed, h.boundary _ le_rfl, fun r hr => ?_⟩
  obtain ⟨v,hv⟩ := suff.lattice z x r hr
  exact ⟨v, (h.hasClass.c1_iff _).mp (by rw [map_nsmul]; exact hv)⟩

theorem packet [Gabber] (hn : 0 < n) (hcop : Nat.Coprime (ringChar k) n)
    (α : U.F.pair.H (ZMod n) 2)
    (zero : ∀ (C : SchFT k) (f : C.X ⟶ U.X), f ≫ U.π = C.π →
      IsProjective C.π → Smooth C.π → IsIntegral C.X → Order.krullDim C.X = 1 →
      Et.pullH (ZMod n) f 2 (U.F.pair.π (ZMod n) 2 α) = 0) :
    ∃ (g : U.X.Gerb) (B : D.Packet n),
      g.HasPairClass (z.pull U.π) (D.scalar • α) ∧ ∀ i, (B.GU i).Charge (g ^ i.val) := by
  obtain ⟨L,T,x,hx⟩ := suff.transport α zero
  obtain ⟨g,hg⟩ := Scheme.Gerb.exists_hasPairClass (z.pull (L.π ≫ L.β)) (D.scalar • x)
  have hgu := relabel z D.flag D.ν_π (relabel z T.φ.flag_fiber (eval_sp _) hg)
  rw [hx] at hgu
  have := L.projective.isProper
  have := L.over.lft
  have := L.over.qc
  have := LocallyOfFiniteType.isLocallyNoetherian (L.π ≫ L.β)
  have := QuasiCompact.compactSpace_of_compactSpace (L.π ≫ L.β)
  have : IsNoetherian L.X := {}
  have dim := (L.π ≫ L.β).topologicalKrullDim_lt_top
  rw [Scheme.topologicalKrullDim_eq] at dim
  obtain ⟨r,hr,h⟩ := Gabber.many dim L.ample (fun i : Fin n => g ^ i.val)
    (fun i => ⟨n,hn,(hg.pow i.val).killed⟩)
  choose G hG using h

  have pointed (i : Fin n) : L.F.PointedTB (G i) := by
    intro m
    have sub : Set.range (L.F.ι m) ⊆ L.F.pair.boundary := by
      rintro _ ⟨p,rfl⟩
      exact (L.F.boundary_iff _).mpr (L.F.nonunit_D p)
    have a := (hG i).pull (L.F.ι m)
    rw [(hg.pow i.val).boundary _ sub] at a
    exact a
  have adm (i : Fin n) (s) : Admissible D.S D.line n ((T.σ s).fiber.gerbMap (g ^ i.val)) := by
    have a := hg.pow i.val
    rw [smul_comm] at a
    exact passes z suff (relabel z (T.σ s).flag_fiber (eval_sp _) a)
  exact ⟨_, ⟨hn,hcop,L,T,r,hr,G,pointed,_,hG,fun i => (hg.pow i.val).killed,adm⟩, hgu, fun i => by
    rw [← map_pow, ← map_pow]
    exact ((hG i).pull T.φ.fiber).pull D.ν⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.DeformationData
