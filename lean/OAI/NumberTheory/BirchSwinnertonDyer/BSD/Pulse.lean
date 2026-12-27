module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.PipeJet

/-!
# Reading a phasewise column in the width slots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Sense.Step
open P2 SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] {S : Sense R p I}
variable {ps qs rs : List (Cut (STw p I))} {a b d : STw p I}
variable (A : Primary) (c : ℝ) {i j : I}

lemma write_feather (h : S.Step ps a qs b) (e : i = j) (r : S.Restr ps qs)
    (m : S.Moored ps i) (n : S.Moored qs j) (x) :
    (S.feather A c m x).app a ≫ h.write (congrArg (fun i => A.printAt i c) e) =
      h.hom 1 ≫ (S.feather A c n x).app b := by
  subst j
  change (S.feather A c m x).app a ≫ h.hom _ = _
  rw [h.hom_res_map r,h.hom_res_map r, Category.assoc,NatTrans.naturality,
    ← Category.assoc,← Category.assoc]
  exact congrArg (· ≫ _) (NatTrans.congr_app (S.res_feather A c m r x).symm a)

lemma write_feather_path (k : S.Step rs d ps a) (h : S.Step ps a qs b)
    (e : i = j) (r : S.Restr ps qs) (m : S.Moored ps i) (n : S.Moored qs j) (x) :
    (k.hom 1 ≫ (S.feather A c m x).app a) ≫ h.write (congrArg (fun i => A.printAt i c) e) =
      (k.trans h).hom 1 ≫ (S.feather A c n x).app b := by
  rw [Category.assoc,h.write_feather A c e r m n,← Category.assoc,k.hom_comp]

end BSD.P4.Sense.Step

namespace BSD.P4.Pin.Tape
open P2 SharedCat

lemma feather_path {α I : Type} {R : Realization} [R.World] {bu : Log.Budget α}
    {B : α → AxBlock ℝ I}
    [Finite I] [LinearOrder I] {s : Sonde R bu B}
    {ps qs rs : List (Cut (STw s.p I))} {a b d : STw s.p I} {X Y Z : R.sat.RAb}
    (A : Primary) (c : ℝ) (x) {i j : I}
    {u : Tape s ((s.sense.slot 1 rs).obj d) Z}
    {v : Tape s ((s.sense.slot (A.printAt i c) ps).obj a) X}
    {w : Tape s ((s.sense.slot (A.printAt j c) qs).obj b) Y}
    {f g h} (t : v.Recites w h) (e : i = j) (r : s.sense.Restr ps qs)
    (m : s.sense.Moored ps i) (n : s.sense.Moored qs j)
    (k : s.sense.Step rs d ps a) (l : s.sense.Step rs d qs b)
    (p : u.Says v (k.hom 1 ≫ (s.sense.feather A c m x).app a) f)
    (q : u.Says w (l.hom 1 ≫ (s.sense.feather A c n x).app b) g) : f ≫ h = g :=
  (p.comp t.says).unique q (k.write_feather_path A c t.step e r m n x)

end BSD.P4.Pin.Tape

namespace BSD.P3.Raw.Cabin.Covers
open P4 Pin Surf Wide Band.Hom

variable {C : Context} {b : Cabin C} {D : Sheet C} {a a' : Spokes}
variable (h : b.Covers D a) (p : Nat.Primes) (n : ℕ)
variable (A : Primary) (c : ℝ)

abbrev pipeBud (x) :=
  sprout D a p n ≫ (h.pipeNote p n A c x).mapJ (h.pipe_allows p n A c x 0)

lemma pipeJet_bud (x) :
    h.pipeJet p n A c x = (glow D p n).hom ≫ h.pipeBud p n A c x := rfl

abbrev pulse (x t) :=
  (h.trunk p n t).hom 1 ≫ (b.pipeTune a p n A c x t).app _

lemma says_pipeBud (x t) :
    (h.room.tapeW p n).Says (h.tapeD (A.pitch c) p n (dial0 (.finite p) t))
      (h.pulse p n A c x t)
      (h.pipeBud p n A c x ≫ (cord D a (A.pitch c) p n).jetπ 0 t) := by
  rw [pipeBud,Category.assoc]
  exact (h.tunes_pipeNote ..).sprout _

set_option maxHeartbeats 30000

variable (j : b.Covers D a') (aa : a ≤ a') (r : a.root = a'.root)

lemma pipeBud_patch (x) :
    h.pipeBud p n A c x ≫ (patch D D a a' A c c p n).mapJ
      ((h.patch_fits A p n j le_rfl aa r le_rfl).refl 0) = j.pipeBud p n A c x := by
  apply Band.jet_ext
  intro t
  obtain ⟨z,m⟩ := h.patch_recites A p n j le_rfl aa r (c := c) (dial0 (.finite p) t)
  rewrite [Category.assoc,mapJ_π _ _ ((h.patch_fits A p n j le_rfl aa r le_rfl).refl t),
    ← Category.assoc]
  exact Tape.feather_path (s := b.micProbe p n) A c x (i := b.axis a.root) (j := b.axis a'.root) z
    (congrArg b.axis r) m
    (b.anchor p n a t) (b.anchor p n a' t)
    (h.trunk p n t) (j.trunk p n t)
    (h.says_pipeBud p n A c x t) (j.says_pipeBud p n A c x t)

include aa r in
lemma pipeL_patch (x) :
    h.pipeL p n A c x ≫ (patch D D a a' A c c p n).mapL = j.pipeL p n A c x := by
  rw [pipeL,pipeL, pipeJet_bud,pipeJet_bud,Category.assoc,
    jetι_mapL _ ((h.patch_fits A p n j le_rfl aa r le_rfl).refl 0),
    ← Category.assoc,Category.assoc (glow D p n).hom,h.pipeBud_patch p n A c j aa r]

end BSD.P3.Raw.Cabin.Covers

end OAI.NumberTheory.BirchSwinnertonDyer
