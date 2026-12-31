module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Depth
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Tile
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.SysAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Apex

/-!
# The full-depth rules and a context for running Cell on one deck
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


variable {E : Point} {X : Sys E.R Area} {S : Scope X}
  {I J K L : Finset ℕ} {r s : ℕ} {w v u : Windows}

lemma Thinner.sub (h : Thinner I r v w) (ji : J ⊆ I) : Thinner J r v w :=
  fun _ hi => h _ (Finset.erase_subset_erase _ ji hi)

namespace Test

variable {a : Test}

lemma Good.tight (h : a.Good I r w) : Tight a.h I r w :=
  fun i hi => (h.win i hi).short

end Test

namespace Crackle

variable {a : Test} {toll : ℝ} (c : Crackle S a toll)
  (soft : S.Clear a.h) (stone : ∀ I : Finset ℕ, I.Nonempty → E.Stone (ambient X I))
include c soft stone

lemma raise_full {hr : r ∈ I}
    (h : a.Paired I r w v) (hu : a.Good I r u)
    (le : Thinner I r w u) {d : WithTop ℝ} (hd : ↑toll ≤ d) (x)
    (hx : x ∈ S.dark hr w v d) :
    ∃ y ∈ S.dark hr u v ⊤, y - x ∈ S.ky hr w d := by
  have st := stone I ⟨_,hr⟩
  have endd := soft.end_dark (hr:=hr) st hu.tight (h.le.trans le)
  have endk := soft.end_ky (hr:=hr) st h.upper.tight
  cases d with
  | top =>
    refine endd.solve endk LinearMap.id x toll fun e he =>
      c.raise hr h hu le he le_rfl x ?_
    exact (soft.end_dark st h.upper.tight h.le).weak le_top hx
  | coe d =>
    exact endd.solve (endk.fix d) LinearMap.id x d fun _ he =>
      c.raise hr h hu le (WithTop.coe_le_coe.mp hd) he x hx

lemma critical_full (f : Flag I J K L r w v)
    (h : a.Paired L r w v) :
    f.Square S ⊤ := by
  have ec {O} (ol : O ⊆ L) (hr : r ∈ O) :
      ConeEnd E (fun d x => x ∈ S.dark hr w v d) ∧
      ConeEnd E (fun d x => x ∈ S.ky hr w d) :=
    ⟨soft.end_dark (stone O ⟨_,hr⟩) (h.upper.tight.sub ol) (h.le.sub ol),
     soft.end_ky (stone O ⟨_,hr⟩) (h.upper.tight.sub ol)⟩
  obtain ⟨ni,di⟩ := ec f.il f.rooted
  obtain ⟨nj,dj⟩ := ec f.jl (f.ij f.rooted)
  obtain ⟨nk,dk⟩ := ec f.kl (f.ik f.rooted)
  obtain ⟨nl,dl⟩ := ec le_rfl (f.il f.rooted)
  constructor
  · intro x hx j k
    exact di.cofinal toll fun _ hd => (c.critical f h hd).left x
      (ni.weak le_top hx) (dj.weak le_top j) (dk.weak le_top k)
  · intro y hy z hz he
    exact ni.solve (dj.both dk) ((rp X f.ij).prod (rp X f.ik)) (y,z) toll
      (fun _ hd => (c.critical f h hd).middle y (nj.weak le_top hy)
        z (nk.weak le_top hz) (dl.weak le_top he))
  · intro u hu
    let g := (rp X f.jl).coprod (-(rp X f.kl))
    have eg z : g z = rp X f.jl z.1 - rp X f.kl z.2 := by simp [g,sub_eq_add_neg]
    obtain ⟨z,⟨hz1,hz2⟩,he⟩ := (nj.both nk).solve dl g u toll (by
      intro d hd
      obtain ⟨y,hy,z,hz,e⟩ := (c.critical f h hd).right u (nl.weak le_top hu)
      exact ⟨(y,z),⟨hy,hz⟩,by rw [eg]; exact e⟩)
    rw [eg] at he
    exact ⟨_,hz1,_,hz2,he⟩

lemma death_full (ij : I ⊆ J) {hr : r ∈ I} {hs : s ∈ J}
    (hL : 1 ≤ a.L) (ne : r ≠ s)
    (h : a.Paired I r w v) (hu : a.Good J s u)
    (path : fan hs u ≤ fan hr w)
    (x : ambient X I)
    (hx : x ∈ S.ky hr w ⊤ ∨ (x ∈ S.dark hr w v ⊤ ∧ SplitPath I r v s u)) :
    rp X ij x ∈ S.ky hs u ⊤ := by
  have st := stone I ⟨_,hr⟩
  refine (soft.end_ky (stone J ⟨_,hs⟩) hu.tight).cofinal toll fun e he => ?_
  let d := max toll (Real.exp (a.M⁻¹ - -a.L)*e + toll)
  have low (x) (hx : 0 < u r x) : -a.L ≤ x :=
    (abs_le.mp ((hu.win r (Finset.mem_erase.mpr ⟨ne,ij hr⟩)).range x hx)).1
  refine c.death ij hr hs ne h hu path (d:=d) (le_max_left ..) he
    ⟨by rw [abs_neg,abs_of_nonneg (zero_le_one.trans hL)],low, le_max_right ..⟩ x ?_
  exact hx.imp ((soft.end_ky st h.upper.tight).weak le_top)
    (fun hh => ⟨(soft.end_dark st h.upper.tight h.le).weak le_top hh.1,hh.2⟩)

end Crackle

namespace Brittle

open Filter

variable {b : ℕ → ℝ} {h : ℝ}

private lemma ev_small {w : Win} (hw : w.Short h) :
    ∀ᶠ L : ℝ in atTop, ∀ k : ℕ, ∀ᶠ M in atTop,
      Test.Small ⟨b,h,L,k,M⟩ w := by
  obtain ⟨l,u,_,hu⟩ := hw
  filter_upwards [eventually_ge_atTop (-l), eventually_ge_atTop u] with L hl hr
  intro k
  obtain ⟨M,_,hM⟩ := Jet.exists_compact k w.smooth w.compact
  filter_upwards [eventually_ge_atTop M] with M' hm
  exact ⟨⟨l,u,by assumption,hu⟩,fun x hx => abs_le.mpr (show -L ≤ x ∧ x ≤ L by
    constructor <;> linarith [hu x hx]), hM.mono hm⟩

private lemma ev_good (hw : Tight h I r w) (unit : ∀ i ∈ I, b i = 1) :
    ∀ᶠ L : ℝ in atTop, ∀ k : ℕ, ∀ᶠ M in atTop,
      Test.Good ⟨b,h,L,k,M⟩ I r w := by
  filter_upwards [eventually_all.mpr (fun i : I.erase r =>
    ev_small (b:=b) (hw i i.property))] with L hL
  intro k
  filter_upwards [eventually_all.mpr (fun i => hL i k), eventually_ge_atTop (I.card:ℝ)]
    with M hw hm
  exact ⟨⟨unit,hm⟩,fun i hi => hw ⟨i,hi⟩⟩

lemma fit (g : Brittle S b h)
    (fi : ∀ i ∈ I, b i = 1) (hw : Tight h I r w) (le : Thinner I r v w)
    (fj : ∀ i ∈ J, b i = 1) (hu : Tight h J s u) :
    ∃ (a : Test) (toll : ℝ),
      Crackle S a toll ∧ S.Clear a.h ∧ 1 ≤ a.L ∧
      a.Paired I r w v ∧ a.Good J s u := by
  obtain ⟨L,wL,vL,uL,hL⟩ :=
    ((ev_good hw fi).and ((ev_good (hw.of le) fi).and
      ((ev_good hu fj).and (eventually_ge_atTop 1)))).exists
  obtain ⟨k,n,C,hc,cr⟩ := g.quantitative L hL
  obtain ⟨M,wM,vM,uM,hM⟩ :=
    ((wL k).and ((vL k).and ((uL k).and (eventually_ge_atTop 1)))).exists
  exact ⟨_,_,cr M hM,g.toClear,hL,⟨wM,vM,le⟩,uM⟩

end Brittle

def scale : ℝ := 10*Free.T+100

open Function

structure Run (X : Sys E.R Area) (D : Deck) extends Scope X where
  a : Test
  toll : ℝ
  active : ∀ i ∈ D.base, a.b i = 1
  brittle : Brittle toScope a.b a.h
  crackle : Crackle toScope a toll
  sheaf : X.Sheaf
  sample_surj : ∀ F, Surjective (sample X F)
  stone : ∀ I : Finset ℕ, I.Nonempty → E.Stone (ambient X I)
  omission : ∀ i : ℤ, i < D.n → Bijective ((X.project (.full D.base)).H i)
  span : scale ≤ a.h
  room : scale ≤ a.L
  size : (D.n : ℝ) ≤ a.M
  inv : a.M⁻¹ ≤ D.η
  button : Jet.Button a.k D a.M
  nonneg : 0 ≤ toll

lemma Brittle.runnable [SysAPI] {b : ℕ → ℝ} {h} (g : Brittle S b h)
    (p : X.Palm b h) (span : scale ≤ h) :
    ∃ toll : Deck → ℝ, Slow toll ∧
      ∀ D : Deck, (∀ i ∈ D.base, b i = 1) → ∃ c : Run X D, c.toll = toll D := by
  obtain ⟨k,n,C,hc,cr⟩ := g.quantitative scale (by unfold scale; linarith [Free.T_ge])
  obtain ⟨M,slow,btn⟩ := Jet.exists_button k
  let P (D : Deck) := M D + D.n + D.η⁻¹
  have ht : Slow (fun D => C * P D ^ n) :=
    (Slow.const (zero_le_one.trans hc)).mul (((slow.add .n).add .η_inv).pow _)
  refine ⟨_,ht,fun D hd => ?_⟩
  have hp : M D ≤ P D := by unfold P; linarith [D.n_pos,inv_pos.mpr D.η_pos]
  have hp' : 1 ≤ P D := (btn D).ge.trans hp
  refine ⟨{
    toScope := S
    a := ⟨b,h,scale,k,P D⟩
    toll := _
    active := hd
    brittle := g
    crackle := cr _ hp'
    sheaf := p.sheaf
    sample_surj := SysAPI.surj X p.sheaf p.shrinks
    stone := fun I hi => SysAPI.stone X p.sheaf p.horizon g.stone _
      (.inr ⟨I,hi,rfl⟩)
    omission := SysAPI.omission X p D.base
    span := span
    room := le_rfl
    size := show _ ≤ P D by unfold P; linarith [(btn D).ge,inv_pos.mpr D.η_pos]
    inv := show (P D)⁻¹ ≤ D.η by
      rw [inv_le_comm₀ (zero_lt_one.trans_le hp') D.η_pos]
      unfold P; linarith [D.n_pos,(btn D).ge]
    button := ⟨hp',fun _ h => ((btn D).inc _ h).mono hp,
      fun _ h _ hs => ((btn D).tile _ h _ hs).mono hp⟩
    nonneg := ht.nonneg D
  }, rfl⟩

namespace Run

variable {D : Deck} (c : Run X D)

lemma clear : c.toScope.Clear c.a.h := c.brittle.toClear

lemma face (fi : I ⊆ D.base) : c.a.Face I :=
  ⟨fun _ hi => c.active _ (fi hi), (Nat.cast_le.mpr (Finset.card_le_card fi)).trans c.size⟩

variable {d : WithTop ℝ}

lemma raise (fi : I ⊆ D.base) {hr : r ∈ I}
    (hu : Tight c.a.h I r u) (hvw : Thinner I r v w) (hwu : Thinner I r w u)
    (quant : d ≠ ⊤ → c.a.Good I r u ∧ c.a.Good I r w ∧ c.a.Good I r v)
    (hd : ↑c.toll ≤ d) (x) (hx : x ∈ c.dark hr w v d) :
    ∃ y ∈ c.dark hr u v ⊤, y - x ∈ c.ky hr w d := by
  by_cases ht : d = ⊤
  · obtain ⟨a,_,cr,soft,_,hp,gu⟩ := c.brittle.fit (c.face fi).unit (hu.of hwu) hvw
      (c.face fi).unit hu
    exact cr.raise_full soft c.stone hp gu hwu (by rw [ht]; exact le_top) x hx
  · obtain ⟨gu,gw,gv⟩ := quant ht
    exact c.crackle.raise_full c.clear c.stone ⟨gw,gv,hvw⟩ gu hwu hd x hx

lemma raise_top (fi : I ⊆ D.base) {hr : r ∈ I}
    (hu : Tight c.a.h I r u) (hvw : Thinner I r v w) (hwu : Thinner I r w u)
    (x) (hx : x ∈ c.dark hr w v ⊤) :
    ∃ y ∈ c.dark hr u v ⊤, y - x ∈ c.ky hr w ⊤ :=
  c.raise fi hu hvw hwu (fun h => (h rfl).elim) le_top x hx

lemma critical (fi : L ⊆ D.base) (f : Flag I J K L r w v)
    (hw : Tight c.a.h L r w) (le : Thinner L r v w)
    (quant : d ≠ ⊤ → c.a.Good L r w ∧ c.a.Good L r v)
    (hd : ↑c.toll ≤ d) :
    f.Square c.toScope d := by
  cases d with
  | top =>
    obtain ⟨a,_,cr,soft,_,hp,_⟩ := c.brittle.fit (c.face fi).unit hw le
      (c.face fi).unit hw
    exact cr.critical_full soft c.stone f hp
  | coe d =>
    obtain ⟨gu,gv⟩ := quant (by simp)
    exact c.crackle.critical f ⟨gu,gv,le⟩ (WithTop.coe_le_coe.mp hd)

lemma death_top (ij : I ⊆ J) (fj : J ⊆ D.base) {hr : r ∈ I} {hs : s ∈ J}
    (ne : r ≠ s)
    (hw : Tight c.a.h I r w) (le : Thinner I r v w) (hu : Tight c.a.h J s u)
    (path : fan hs u ≤ fan hr w)
    (x : ambient X I)
    (hx : x ∈ c.ky hr w ⊤ ∨ (x ∈ c.dark hr w v ⊤ ∧ SplitPath I r v s u)) :
    rp X ij x ∈ c.ky hs u ⊤ := by
  obtain ⟨a,_,cr,soft,hL,hp,gu⟩ := c.brittle.fit (c.face (ij.trans fj)).unit hw le
    (c.face fj).unit hu
  exact cr.death_full soft c.stone ij hL ne hp gu path x hx

end Run

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
