module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.Roll
import OAI.NumberTheory.Langlands.TrialBasic

/-!
# Normalizing a rotor by spectator
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

namespace Stage
variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {G H : Stock K S}
    {σ : SpoolData K} {s : Stage σ S} {t : ℝ}

    {P : WireSys K} {B : ChartBook S} {M : PackOn B K}
    {g : Console M P G}
    {X Y Z : K}

variable {r : Track K} (V : K)

@[instance_reducible]
def Track.roll (r : Track K) : Track K where
  L := r.L ⊗ₒ V
  T b := r.T b ⊗ₒ V
  read b := r.read b ▷ₐ V

theorem Track.Grade.roll {A ρ} (h : r.Grade σ A ρ) :
    (r.roll V).Grade σ A (ρ * σ.mass V) where
  size b := by
    change σ.mass (r.T b ⊗ₒ V) = _
    rw [σ.mul,h.size,mul_assoc]
  total := by
    change σ.mass (r.L ⊗ₒ V) = _
    rw [σ.mul,h.total,mul_assoc]
  parts := by
    intro a b ha hab hb
    obtain ⟨p,hp,W,q,hW,i,j,e⟩ := h.parts ha hab hb
    let f := tRight V
    refine ⟨f.map p,((f.map_seq ..).symm.trans (congrArg f.map hp)),
      W ⊗ₒ V,f.map q,?_,f.map i,f.map j,?_⟩
    · rw [σ.mul,hW,mul_assoc]
    · rw [← f.map_seq, ← f.map_seq, ← f.map_add, e, f.map_aid];rfl

variable [Wires.ExtensionKit.{0,0}]
    (e : Pocket P (r.on s) t)

@[instance_reducible]
def Pocket.scrolled : Pocket P ((r.roll V).on s) t where
  place b := s.D.R.active.wr (e.place b) (s.root V)
  film b _ z := roll (s.root V) (e.film b z)

theorem scroll_proj (b) (z : P.pred X) :
    (e.scrolled V).projected b z = roll (s.root V) (e.projected b z) :=
  (roll_proj (s.root V) (e.film b z) ((r.on s).read b)).symm

theorem scroll_flag (b a) (X : K) :
    (e.scrolled V).flag b a X = roll (s.root V) (e.flag b a X) :=
  (roll_proj (s.root V) (e.endpt a X) ((r.on s).read b)).symm

variable {e}
theorem scroll_fits {A} (h : e.Fits A) : (e.scrolled V).Fits A where
  endpt hb X :=
    (roll_place (X := X) (t := t) (s.root V) (e.place _)).symm.trans
      (congrArg (roll _) (h.endpt hb X))
  read {b} hb := by
    change s.D.R.active.wr (e.place b) (s.root V) ≫ₐ
      s.D.W.wire.map ((r.on s).read b ▷ₐ s.root V) = _
    rw [← s.D.R.active.wr_passive, ← Active.wr_seq,h.read hb, Active.wr_aid]
    rfl
  within hb _ p := roll_mono _ (h.within hb p)
  mono ha hab hb _ p := roll_mono _ (h.mono ha hab hb p)
  place_empty hb := (h.place_empty hb).wr _

namespace Rotor

variable [Serre.Available.{0}] [Brew] {k : Sky s G H}
    {O : Orchestra σ G H} {p : s.Score O.motif} {ζ : Tie G H}
    (R : s.Rotor P t)

@[instance_reducible]
def scrolled : s.Rotor P t where
  r := R.r.roll V
  x := R.x.scrolled V
  y := R.y.scrolled V

omit [Serre.Available] [Brew] in
private theorem column {L : K} {C : Ac.{0}} {F : AF K C} (a : Active F)
    (q : ∀ {X Y}, Mor (F X) (F Y) → s.Ray X Y)
    (map : ∀ {X Y} (u : Mor X Y), q (F.map u) = s.D.W.wire.map (s.root.map u))
    (seq : ∀ {X Y Z} (u : Mor (F X) (F Y)) (v : Mor (F Y) (F Z)),
      q (u ≫ₐ v) = q u ≫ₐ q v)
    (wr : ∀ {X Y} (u : Mor (F X) (F Y)),
      q (a.wr u V) = s.D.R.active.wr (q u) (s.root V))
    (f : Mor (F (X ⊗ₒ L)) (F (X ⊗ₒ L))) :
    ∃ g : Mor (F (X ⊗ₒ L ⊗ₒ V)) (F (X ⊗ₒ L ⊗ₒ V)),
      (s.D.W.coeff (q g) t).range =
        roll (L := s.root L) (X := X) (s.root V) (s.D.W.coeff (q f) t).range := by
  refine ⟨F.map (tAssoc X L V).inv ≫ₐ a.wr f V ≫ₐ F.map (tAssoc X L V).hom,?_⟩
  rw [roll_column,seq,seq,map,map,wr];rfl

omit [Serre.Available] [Brew] [Wires.ExtensionKit] in
private theorem score_wr (p : s.Score O.motif) (f : O.Arrow X Y) :
    p.fixed (O.active.wr f V) = s.D.R.active.wr (p.fixed f) (s.root V) :=
  p.wr (s.root X) (s.root Y) (fun _ => f) (s.root V)

private theorem floor_wr (hk : k.floor.Laws H.stored) (f : H.arr X Y) :
    k.floor.fixed (H.A.wr f V) = s.D.R.active.wr (k.floor.fixed f) (s.root V) :=
  hk.whisker (s.root X) (s.root Y) (fun _ => f) (s.root V)

omit [Serre.Available] [Brew] in
private theorem clip {A} (h : Clip p A e) : Clip p A (e.scrolled V) where
  place {b} hb := by
    obtain ⟨f,hf⟩ := h.place hb
    exact ⟨O.active.wr f V,by rw [score_wr,hf];rfl⟩
  film {b} hb X z := by
    obtain ⟨f,hf⟩ := h.film hb z
    change ∃ _, _ = roll (s.root V) (e.film b z)
    rw [← hf]
    exact column V O.active p.fixed (fun u => p.map (s.root.map u))
      (fun {X Y Z} a b => p.seq (s.root X) (s.root Y) (s.root Z) (fun _ => a) (fun _ => b))
      (score_wr V p) f

variable {R} {d ρ : ℝ}

theorem Works.scroll (hk : k.floor.Laws H.stored) (h : Works p k g ζ d ρ R) :
    Works p k g ζ d (ρ * σ.mass V) (R.scrolled V) where
  rail := h.rail.roll V
  x := scroll_fits V h.x
  y := scroll_fits V h.y
  fixed hb := by
    obtain ⟨f,hf⟩ := h.fixed hb
    exact ⟨H.A.wr f V, by rw [floor_wr V hk,hf];rfl⟩
  clipX := clip V h.clipX
  clipY := clip V h.clipY
  columns {X} z := by
    change ∃ _, _ = (R.x.scrolled V).projected t z
    obtain ⟨f,hf⟩ := h.columns z
    rw [scroll_proj, ← hf]
    exact column V H.A k.floor.fixed (fun u => hk.wire (s.root.map u))
      (fun {X Y Z} a b => hk.seq (s.root X) (s.root Y) (s.root Z) (fun _ => a) (fun _ => b))
      (floor_wr V hk) f
  quiet z := by
    change s.D.R.SupportsSb ⊥ ((R.x.scrolled V).projected t z)
    rw [scroll_proj]
    exact roll_quiet _ (h.quiet z)
  cyl ht := by
    change (R.x.scrolled V).Cyl ht t
    intro Z X z
    rw [scroll_proj,scroll_proj]
    exact roll_left (s.root V) _ _ (h.cyl ht Z z)
  clear z q hz := by
    change (R.x.scrolled V).projected t z = _
    rw [scroll_proj,h.clear z q hz]
    exact roll_cyl (L := s.root (R.r.T t)) (s.root V) (bare k g t z)
  volume hb _ z := by
    change (len s.D.C).sb (roll _ _) = (len s.D.C).sb (roll _ _)
    rw [sb_roll,sb_roll,h.volume hb]
  image {b} hb X Y z u := by
    have m (x) :
        (((s.reel t (s.root R.r.L ⊗ₒ s.root V)).map u).push (roll (s.root V) x)) =
          roll (s.root V) (((s.reel t (s.root R.r.L)).map u).push x) :=
      (roll_map _ _ _).symm
    change (len s.D.C).sb (((s.reel t (s.root R.r.L ⊗ₒ s.root V)).map u).push
      (roll (s.root V) (R.x.film b z))) ≤
      (len s.D.C).sb (((s.reel t (s.root R.r.L ⊗ₒ s.root V)).map u).push
      (roll (s.root V) (R.y.film b z)))
    rw [m,m,sb_roll,sb_roll]
    exact mul_le_mul_of_nonneg_right (h.image hb z u) (s.D.W.rank_nonneg _)

variable (R)

omit [Serre.Available] [Brew] in
private theorem trial_roll (a b : ℝ) (j : PPTrial P.pred Unit X) :
    (R.scrolled V).trial a b j = R.trial a b j * σ.mass V := by
  rw [trial,trial, ← s.rank_root V, ← sb_roll]
  apply congrArg
  symm
  exact (rollPP (s.root V) t (s.root (R.r.T b))).app_read_of j
    (fun z => (scroll_proj V R.x b z).symm) (fun _ => (scroll_flag V R.x b a _).symm)

private theorem thickness_roll (a b : ℝ) (z : P.pred X) :
    (R.scrolled V).thickness k g a b z =
      R.thickness k g a b z * σ.mass V := by
  rw [thickness,thickness,sub_mul, ← s.rank_root V, ← sb_roll, ← sb_roll]
  rw [roll_inf,roll_sup]
  erw [roll_cyl (L := s.root R.r.L) (s.root V) (bare k g t z)]
  rfl

theorem Bundle.normal {ρ : s.I → ℝ} {r : s.I → s.Rotor P t}
    (hk : k.floor.Laws H.stored) (size : ∀ x : ℝ, 0 ≤ x → ∃ V, σ.mass V = x)
    (ht : 0 < t) (h : Bundle p k g ζ d ρ r) :
    ∃ r' : s.I → s.Rotor P t, Bundle p k g ζ d (fun _ => 1/t) r' := by
  choose V hV using fun i => size (t * ρ i)⁻¹ (inv_nonneg.mpr (mul_nonneg ht.le (h.pos i).le))
  refine ⟨fun i => (r i).scrolled (V i), fun i => by positivity,?_,?_,?_,?_⟩
  · intro i
    have e : ρ i * σ.mass (V i) = 1/t := by
      rw [hV]
      field_simp [(h.pos i).ne']
    exact e ▸ (h.works i).scroll (V i) hk
  · intro b hb hb' a ha X j
    simpa only [trial_roll,hV, one_mul,mul_inv_cancel₀ ht.ne',mul_one,inv_one,div_eq_mul_inv] using
      h.runs hb hb' ha j
  · intro X z
    exact (h.crossing z).mono fun i hi => roll_mono (s.root (V i)) hi
  · intro X z ε hε
    simpa only [thickness_roll,hV, one_mul,mul_inv_cancel₀ ht.ne',mul_one,inv_one,div_eq_mul_inv] using
      h.thin z hε
end Rotor
end Stage

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
