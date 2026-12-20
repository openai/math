module
public import OAI.NumberTheory.BSD.C11.G.Accord
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Ultra
public import OAI.NumberTheory.BSD.Cat.Ultra.Limit

/-! # Pairing and pattern at limit -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.G
open Paints MatrixDegree Filter Topology ShaFiniteness Stage Obj HeckeWeil.AR

variable {ι : Type*} {u : Ultrafilter ι}

private lemma pair_upper
    {P : Paint} {L M : ι → Type*} {L' M' : Type*}
    [∀ i, RankLat (L i)] [∀ i, RankLat (M i)] [RankLat L'] [RankLat M']
    {d : ∀ i, MatrixDegree P (L i)} {e : ∀ i, MatrixDegree P (M i)}
    {D : MatrixDegree P L'} {E : MatrixDegree P M'}
    {R : RLim u 1 L L'} {S : RLim u 1 M M'}
    (ld : RankLimit R d D) (le : RankLimit S e E)
    {a b x y} (lx : R.lim a = x) (ly : S.lim b = y)
    {c : ι → P.Swatch} {t} (hc : Tendsto c u (𝓝 t))
    (h : ∀ᶠ i in (u : Filter ι), (d i).reg (a i) ∧ (e i).reg (b i) ∧
      c i ≤ (d i).d (a i) + (e i).d (b i)) :
    D.reg x ∧ E.reg y ∧ t ≤ D.d x + E.d y := by
  subst x y
  obtain ⟨A, hA⟩ := ld.bdd
  obtain ⟨B, hB⟩ := le.bdd
  have ha := h.mono fun _ => And.left
  have hb := h.mono fun _ hh => hh.2.1
  have hr := (ld.limit_lower ha (hc.sub_const B) (by
    filter_upwards [h,hB] with i k g
    exact sub_le_iff_le_add.mpr (k.2.2.trans (add_le_add le_rfl (g _ k.2.1))))).1
  have hs := (le.limit_lower hb (hc.sub_const A) (by
    filter_upwards [h,hA] with i k g
    exact sub_le_iff_le_add'.mpr (k.2.2.trans (add_le_add (g _ k.1) le_rfl)))).1
  exact ⟨hr, hs, ((ld.cap ha hr).add (le.cap hb hs)).limit_le hc (h.mono fun _ k => k.2.2)⟩

variable {β : Set.Ioc (0 : ℝ) 1}
variable {C : ι → Stage} [∀ i, (C i).Full] {B : Stage} [B.Full]
variable {t : Transport C B} [t.Exact]
variable {V W : ∀ i, (C i).Obj} {X Y : B.Obj}
variable {d : ∀ i, PlaneDegree β (V i).Cut} {e : ∀ i, PlaneDegree β (W i).Cut}
variable {f : ∀ i, PlaneDegree β (V i ×ₒ W i).Cut}
variable {D : PlaneDegree β X.Cut} {E : PlaneDegree β Y.Cut} {F : PlaneDegree β (X ×ₒ Y).Cut}

lemma Pairing.limit {h : t.Ultra u} {l : t.Link V X} {m : t.Link W Y}
    (ld : RankLimit (l.rLim h) d D) (le : RankLimit (m.rLim h) e E)
    (lf : RankLimit ((l.prod m).rLim h) f F)
    (p : ∀ i, Pairing (d i) (e i) (f i)) :
    Pairing D E F := by
  have lower {x y} (hx : D.reg x) (hy : E.reg y) :
      F.reg (x.prod y) ∧ D.d x + E.d y ≤ F.d (x.prod y) := by
    obtain ⟨a,ha⟩ := ld.recover hx
    obtain ⟨b,hb⟩ := le.recover hy
    have eq : ((l.prod m).rLim h).lim (fun i => (a i).prod (b i)) = x.prod y :=
      (show l.relCut a x from ha.lim).prod hb.lim
    rw [← eq]
    have ev := ha.eventually_reg.and hb.eventually_reg
    apply lf.limit_lower (ev.mono fun i k => (p i).reg k.1 k.2) (ha.d.add hb.d)
    exact ev.mono fun i k _ => ((p i).dm_prod k.1 k.2).ge
  have upper {x : X.Cut} {y} (hr : F.reg (x.prod y)) :
      D.reg x ∧ E.reg y ∧ F.d (x.prod y) ≤ D.d x + E.d y := by
    obtain ⟨c,hc⟩ := lf.recover hr
    have eq : (l.prod m).relCut c (x.prod y) := hc.lim
    have lx := (l.rel_inl m).comap eq
    have ly := (l.rel_snd m).map eq
    rw [show (inl ..).comap (x.prod y) = x by ext; simp] at lx
    rw [show (snd ..).map (x.prod y) = y by simp] at ly
    refine pair_upper ld le lx ly hc.d (hc.eventually_reg.mono fun i k => ?_)
    obtain ⟨a,b,c⟩ := (p i).split_left k
    exact ⟨a,b,fun _ => c⟩
  constructor
  · exact ⟨fun hr => ⟨(upper hr).1, (upper hr).2.1⟩, fun ⟨hx,hy⟩ => (lower hx hy).1⟩
  · intro x y hx hy
    obtain ⟨hr,hv⟩ := lower hx hy
    exact congrFun ((upper hr).2.2.antisymm hv) ()

omit [∀ i, (C i).Full] [B.Full] in
lemma Pattern.limit {l : t.Link V X} {m : t.Link W Y}
    (h : t.Limit u)
    {k : ∀ i, Bool → Bool → (V i).Cut} {c : ∀ i, Bool → Bool → V i ⟶ₒ V i}
    {r : ι → ℝ} {L : ∀ i, Bool → Bool → (V i ×ₒ W i).Cut}
    {k' : Bool → Bool → X.Cut} {c' : Bool → Bool → X ⟶ₒ X}
    {r' : ℝ} {L' : Bool → Bool → (X ×ₒ Y).Cut}
    (p : ∀ i, Pattern (k i) (c i) (r i) (L i))
    (hk : ∀ a b, l.relCut (fun i => k i a b) (k' a b))
    (hc : ∀ a b, l.relHom l (fun i => c i a b) (c' a b))
    (hr : Tendsto r u (𝓝 r'))
    (hL : ∀ a b, (l.prod m).relCut (fun i => L i a b) (L' a b)) :
    Pattern k' c' r' L' where
  pos a := (hL true a).le ((hk true a).prod m.rel_top) (fun i => (p i).pos a)
  neg b := ((hk false b).prod m.rel_bot).le (hL false b) (fun i => (p i).neg b)
  map a b := (((hc a b).prodMap m.rel_id).map (hL true a)).le (hL false b)
    (fun i => (p i).map a b)
  length a b := by
    have hr' : Tendsto (fun i => if a then 0 else r i) u (𝓝 (if a then 0 else r')) := by
      cases a
      · exact hr
      · exact tendsto_const_nhds
    exact tendsto_nhds_unique (h.tendsto_len (hL a b))
      (((h.tendsto_len (hk a b)).add hr').congr (fun i => by
        rw [(p i).length, Pi.one_apply, one_mul, one_mul]))

end OAI.NumberTheory.BSD.C11.G
