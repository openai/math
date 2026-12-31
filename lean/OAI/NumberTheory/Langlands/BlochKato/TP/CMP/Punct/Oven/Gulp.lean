module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Reader
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Imprint

/-!
# Virtual evaluation on finite pages
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Oven

open Studio Function
open Filter hiding map

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (F : Oven K)
  {A B : Finset ℕ} {i j : ℕ} {c d e : Paint K} {a b : ℝ}

section
variable {R : Type} [Ring R]
variable {X : Type} [AddCommGroup X] [Module R X]
variable {Y : Type} [AddCommGroup Y] [Module R Y]
variable {Z : Type} [AddCommGroup Z] [Module R Z]
    (f : X →ₗ[R] Y) (g : X →ₗ[R] Z)
    (h : f.ker ≤ g.ker) {p : Submodule R Y} (w : f.range = p)

def drape : p →ₗ[R] Z :=
  ((f.ker.liftQ g h).comp f.quotKerEquivRange.symm.toLinearMap).comp
    (Submodule.inclusion w.ge)

theorem drape_apply (x) (m : f x ∈ p) : drape f g h w ⟨f x,m⟩ = g x := by
  change f.ker.liftQ g h (f.quotKerEquivRange.symm (f.quotKerEquivRange (f.ker.mkQ x))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

end

namespace Reader

open Return
open scoped Classical
variable {F} (r : F.Reader)

def strat : Strat F.E r.loc := ⟨r.tail,r.fil.anti _, r.lit.good.exhaust _⟩

abbrev sky := r.strat.Space F.T

def out (p : Pegs K r.face d) : Obj F.T (F.V r.face d) →ₗ[F.target.R] r.sky :=
  r.strat.emit F.T (r.read p)

theorem out_sea (p : Pegs K r.face d) (x) : r.out p x ∈ r.strat.sea F.T :=
  let ⟨_,q⟩ := r.bound p
  r.strat.pool_sea _ _ (r.strat.emit_pool F.T _ q _)

theorem out_initial (x) : r.out Pegs.zero x ∈ r.strat.pool F.T 0 :=
  r.strat.emit_pool F.T _ r.initial _

theorem out_covers (p : Pegs K r.face d) (h : F.pin r.root a ≤ d) :
    r.strat.pool F.T (-a) ≤ (r.out p).range :=
  r.strat.pool_le_emit F.T _ r.full (r.dense p h)

private theorem low (p : Pegs K r.face d) (a) :
    ∃ b, ∀ x, x.val ∈ F.pocket r.face d r.face b → r.read p x ∈ r.tail a := by
  obtain ⟨b,hb,g⟩ := ((eventually_ge_atTop 0).and
    (r.face.eventually_all.mpr fun i hi => r.deeper p hi a)).exists
  refine ⟨b, ?_⟩
  let sub := (F.V r.face d).subtype
  have w : F.pocket r.face d r.face b ≤ ((r.tail a).comap (r.read p)).map sub := by
    apply F.pocket_bound
    intro i hi x hx
    refine ⟨⟨x,F.V_sub (sub_le_self _ (F.tooth_nonneg ..)) hx⟩,g i hi _ ?_,rfl⟩
    simpa [tooth,depth,r.row.ne hi,hb] using hx
  intro x hx
  obtain ⟨y,hy,e⟩ := w hx
  have : y = x := Subtype.ext e
  exact this ▸ (show r.read p y ∈ r.tail a from hy)

theorem coated (p : Pegs K r.face d) (h : F.Good r.face (fun _ => d)) :
    (plate h).ker ≤ (r.out p).ker := by
  intro x hx
  apply (r.strat.emit_zero F.T _ _).mpr
  intro a
  obtain ⟨b,g⟩ := r.low p a
  exact shadow_imp F.T (f := (F.V r.face d).subtype) g
    (F.fog_le b ((plate_zero h x).mp hx))

@[no_expose] def sip (p : Pegs K r.face d) (h : F.Good r.face (fun _ => d)) :
    F.box r.face (fun _ => d) →ₗ[F.target.R] r.sky :=
  drape _ _ (r.coated p h) (plate_range h)

section
variable (p : Pegs K r.face d) (h : F.Good r.face (fun _ => d))

theorem sip_plate (x) (m) : r.sip p h ⟨plate h x,m⟩ = r.out p x :=
  drape_apply ..

theorem sip_range : (r.sip p h).range = (r.out p).range := by
  apply le_antisymm
  · rintro _ ⟨⟨y,hy⟩,rfl⟩
    obtain ⟨x,rfl⟩ := (plate_range h).ge hy
    exact ⟨x,(r.sip_plate ..).symm⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨_, r.sip_plate p h x ((plate_range h).le ⟨_,rfl⟩)⟩

end

/-- Constant-denominator image. -/
def shade (d) := shadow F.T ((F.heat r.face).Deno F.F r.cut d)

theorem shade_le : r.shade d ≤ F.sheet r.face (fun _ => d) :=
  shadow_mono F.T ((F.heat r.face).deno_sub F.F r.nn)

theorem killed (p : Pegs K r.face d) {x}
    (hx : map F.T (F.V r.face d).subtype x ∈ r.shade d) :
    r.out p x = 0 := by
  apply (r.strat.emit_zero F.T _ _).mpr
  intro a
  exact shadow_imp F.T (fun y h => by
    rw [(r.zero p y).mpr h]; exact Submodule.zero_mem _) hx

theorem almost (p : Pegs K r.face d) (hd : 0 ≤ d) {x}
    (hx : r.out p x = 0) (a) :
    map F.T (F.V r.face d).subtype x ∈ r.shade d ⊔ F.pierce r.face (fun _ => d) r.face a := by
  change _ ∈ shadow F.T _ ⊔ shadow F.T (F.pocket _ _ _ a)
  rw [← shadow_sup]
  exact shadow_imp F.T (fun _ h =>
    (sup_le_sup_left (F.pocket_one r.port.here) _) (r.tight p hd (F.depth_nonneg ..) h))
    ((r.strat.emit_zero F.T _ _).mp hx _)

theorem passes (p : Pegs K r.face d) (h : F.Good r.face (fun _ => d)) (hd : 0 ≤ d)
    (y) : r.sip p h y = 0 ↔ y.val ∈ F.steps.pass (r.shade d) := by
  rcases y with ⟨y,hy⟩
  constructor
  · obtain ⟨x,rfl⟩ := (plate_range h).ge hy
    rw [sip_plate]
    intro hx
    have g : Solid (F.steps.pass (r.shade d)) :=
      F.steps.solid_pass (shadow_solid F.T F.raw_full _) (r.shade_le.trans h.dom)
    change plate h x ∈ _
    refine (Submodule.span_singleton_le_iff_mem ..).mp (h.approx g.shut (fun a =>
      (Submodule.span_singleton_le_iff_mem ..).mpr ?_))
    rw [nib,← F.steps.pass_sup (r.shade_le.trans h.dom)]
    exact F.imprint_pass _ _ (r.almost p hd hx a)
  · intro g
    obtain ⟨x,hx,rfl⟩ := plate_cover h r.shade_le g
    rw [sip_plate]
    exact r.killed p hx

private theorem pass_sum (h : F.Good r.face (fun _ => d)) {S : Set (Paint K)}
    (hf : S.Finite) (hs : S ⊆ r.cut) :
    F.steps.pass (shadow F.T (⨆ c ∈ S, F.V r.face (d - c))) =
      ⨆ c ∈ S, F.box r.face (fun _ => d - c) := by
  induction S,hf using Set.Finite.induction_on with
  | empty => simp
  | @insert c S n _ ih =>
    rw [iSup_insert,iSup_insert,shadow_sup,F.steps.pass_sup,ih]
    · rfl
    · exact (Set.subset_insert ..).trans hs
    · exact (shadow_mono F.T (F.V_sub (sub_le_self _ (r.nn c (hs (by simp)))))).trans h.dom

theorem sip_zero (p : Pegs K r.face d) (h : F.Good r.face (fun _ => d)) (hd : 0 ≤ d)
    (y) : r.sip p h y = 0 ↔ y.val ∈ ⨆ c ∈ r.cut, F.box r.face (fun _ => d - c) := by
  rw [← r.pass_sum h r.fin (by rfl)]
  exact r.passes p h hd y

theorem sip_mono (p : Pegs K r.face d) (q : Pegs K r.face e)
    (h : F.Good r.face (fun _ => d)) (k : F.Good r.face (fun _ => e))
    (w : d ≤ e) {x} (m n) :
    r.sip p h ⟨x,m⟩ = r.sip q k ⟨x,n⟩ := by
  obtain ⟨x,rfl⟩ := (plate_range h).ge m
  let f := Submodule.inclusion (F.V_sub (A := r.face) w)
  rw [sip_plate]
  revert n; rw [plate_more h k (F.V_sub w)]; intro n
  rw [sip_plate,out,out,
    show r.read p = (r.read q).comp f from LinearMap.ext (r.read_mono p q w),
    Strat.emit_comp]

variable {r} {s : F.Reader} (l : r.Link s)

theorem Link.cont : r.strat.Cont s.strat (l.f.loc F.v) :=
  l.sync.awake F.v

abbrev Link.sent := r.strat.send F.T _ l.cont

theorem Link.sipping (p : Pegs K r.face d) (q : Pegs K s.face e)
    (h : F.Good r.face (fun _ => d)) (k : F.Good s.face (fun _ => e))
    (w : d ≤ e) {x} (m n) :
    l.sent (r.sip p h ⟨x,m⟩) = s.sip q k ⟨x,n⟩ := by
  obtain ⟨x,rfl⟩ := (plate_range h).ge m
  rw [sip_plate]
  revert n; rw [plate_more h k (F.V_mono l.sub w)]; intro n
  have eq : (l.f.loc F.v).comp (r.read p) =
      (s.read q).comp (Submodule.inclusion (F.V_mono l.sub w)) :=
    LinearMap.ext (l.natural p q w)
  rw [sip_plate,out,out,Link.sent,Strat.send_emit,eq,Strat.emit_comp]

end Reader

end Oven
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
