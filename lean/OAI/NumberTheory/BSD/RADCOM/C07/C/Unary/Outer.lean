module
import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Patch
import OAI.NumberTheory.BSD.RADCOM.Pencil.Product
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Remote
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.UL
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundProduct
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Transform

/-!
# Outer limit passage for rotation

Preservation of flat cuts and coupons at an UL of resets.
Endgame: conditional on Portal and single rotations.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot

open Sheet Pen Filter Topology
open scoped Quaternion

set_option maxHeartbeats 60000

variable {T : Tower} {G N : Sheet} [UPTheory] {u : Ultrafilter ℕ}

variable [G.Tensor] [G.Linear KB] [G.Ab] [G.Length] [G.Rectangle] [G.Biexact] [G.Compatible KB] [G.ProductLength]

section
variable [T.Laws] [Laws]

namespace Coupon

lemma Exhibits.tendsto_gram
    {c : Coupon T (UP u (fun _ => G))} {F Q' : Pen T (UP u (fun _ => G))}
    {Q : ℕ → Pen T G} {Y : Tests T G}
    (hq : c.Exhibits F Q') (h : c.Stage F) (hy : Y.Valid)
    (hc : Conv u Q Q') (hf : ∀ᶠ j in u, (Q j).Fine) (d x z) :
    Tendsto (fun j => (Q j).gram Y Ob.rk d x z) u
      (𝓝 (c.gram (Y.push (UP.diag u G)) F d x z)) := by
  have hv := hy.pushT (UP.diag u G)
  rw [hq.gram h hv]
  have ht := hc.tendsto_gram hf hq.fine (.of_forall fun _ => hy) hv
    (fun _ hs => .const (hy.fine hs).domain.grid (hy.fine hs).nonempty u)
    (tendsto_const_nhds (x := d))
  exact (show Continuous (fun w : HMat ℕ => w x z) from by fun_prop).continuousAt.tendsto.comp ht

lemma exhibits_ul {c : Coupon T G} {F Q : ℕ → Pen T G} {S D}
    (h : ∀ j, c.Stage (F j)) (e : ∀ j, c.Exhibits (F j) (Q j))
    (hs : ∀ j, (F j).supp = S) (hf : ULFits u F D)
    (h' : (c.push (UP.diag u G)).Stage (ul u F S D)) :
    ∃ Q', (c.push (UP.diag u G)).Exhibits (ul u F S D) Q' ∧ Conv u Q Q' := by
  let P j := c.Z.prod (F j)
  let S' := c.Z.supp ∪ S
  let B := boxDom c.Z.dom D
  have hz : ULFits u (fun _ => c.Z) c.Z.dom :=
    ⟨fun hd => .of_forall fun _ => hd, fun _ => .const ..⟩
  have joints : ∀ᶠ j in u, (P j).Joint c.Z (F j) := .of_forall (fun j => (h j).product.toJoint)
  have hp : ULFits u P B := hz.boxDom hf joints
  have hb : Widths S' B := h'.left.toWidths.boxDom h'.right.toWidths
  have eq := h'.product.eqOn (hz.joint hf h'.disjoint joints)
    h'.prod.act (hp.act hb (.of_forall fun j => (h j).prod.act))
    h'.left.toWidths h'.right.toWidths
  have sub : c.D ⊆ B := h'.subset
  have eq' : ((c.push (UP.diag u G)).pair (ul u F S D)).EqOn
      (ul u (fun j => c.pair (F j)) S' c.D) c.D :=
    ⟨(eq.mono sub).obj, (eq.mono sub).map⟩
  choose a ha using fun j => (e j).presents
  have pp : ULFits u (fun j => c.pair (F j)) c.D :=
    ⟨fun hd => .of_forall fun _ => hd, fun hd => hp.obj (sub hd)⟩
  have hq : ULFits u Q c.D := by
    refine ⟨fun hd => .of_forall fun j => (e j).subset hd,
      fun hd => (pp.obj hd).of_le (.of_forall fun j => ?_)⟩
    exact ((ha j).on hd).tgt ▸ ((ha j).on hd).src ▸ ((ha j).epi hd).rk_le
  have grid : Grid S' c.D := h'.grid
  have qs : ∀ᶠ j in u, (Q j).supp = S' :=
    .of_forall fun j => by rw [(e j).supp, hs]
  have qe : ∀ᶠ j in u, (Q j).Ex := .of_forall fun j => (e j).fine.ex
  have hd := hq.hull (grid.cofinal h'.nonempty) qe qs
  let Q' := ul u Q S' (hull S' c.D)
  have fine : Q'.Fine :=
    ⟨hd.ex grid.hull qe, hd.linear (.of_forall fun j => (e j).fine.linear),
      h'.nonempty.mono grid.subset_hull⟩
  refine ⟨Q', ⟨fine, rfl, grid.subset_hull, ?_⟩, qs, Q'.dom, fine.domain.grid,
    fine.nonempty, subset_rfl, hd, _, IsoOn.refl ..⟩
  have fits {d} (hd : d ∈ c.D) : UP.FitsArr u (fun j => a j d) :=
    .of_on (pp.obj hd) (hq.obj hd) (.of_forall fun j => (ha j).on hd)
  exact ⟨_, (pp.homOn hq (fun _ hd => .of_forall fun _ => hd)
      (.of_forall fun j => (ha j).toHomOn)).of_eqOn eq' (.refl ..),
    fun hd => UP.arr_epi (fits hd) (.of_forall fun j => (ha j).epi hd),
    fun hd => (UP.cut_ker (fits hd)).symm.trans
      (UP.cut_congr (.of_forall fun j => (ha j).ker hd))⟩

end Coupon
end

section
omit [UPTheory] [G.Tensor] [G.Ab] [G.Length] [G.Rectangle] [G.Biexact] [G.Compatible KB]
  [G.ProductLength]

lemma Coupon.Stage.push {H : Sheet} [H.Linear KB] (L : G.Map H) [L.Total] [L.PP] [L.Linear KB]
    {c : Coupon T G} {F} (h : c.Stage F) :
    (c.push L).Stage (F.push L) :=
  ⟨h.left.pushT L, h.right.pushT L, h.disjoint, h.grid, h.nonempty, h.subset⟩

end

variable [N.Tensor] [N.Ab] [N.Length]
variable (η : N.Map G) [η.Total] [η.PP] [η.LengthPreserving] {r : Recipe} {U : N.Ob}
variable (u)

@[expose]
def outer (R : ℕ → Reset T r U) : Remote η u T r U where
  g v := ul u (fun j => (R j).g η v) v.pen.supp v.pen.dom
  supp _ := rfl
  dom _ := rfl
  obj v d := UP.ob_congr (.of_forall fun j => congrArg η.ob ((R j).obj ..))
  lift v d d' s := by
    let a j := ((R j).apply v).map d d' s
    have on : ∀ᶠ j in u, a j :ₒ v.pen.obj d * U ⟶ v.pen.obj d' * U :=
      .of_forall fun j => by rw [← (R j).obj, ← (R j).obj]; exact Pen.map_on ..
    exact ⟨UP.arr u a, UP.arr_on on, UP.map_arr _ (.of_on (.const ..) (.const ..) on)⟩

namespace outer
variable {R : ℕ → Reset T r U} {v w : Voter T N r}

omit [UPTheory] [G.Tensor] [G.Linear KB] [G.Ab] [G.Rectangle] [G.Biexact]
  [G.Compatible KB] [G.ProductLength] [N.Ab] [N.Length] [η.Total] [η.PP]
  [η.LengthPreserving] in
private lemma fits : ULFits u (fun j => (R j).g η v) v.pen.dom where
  mem hd := .of_forall fun _ => by rw [Reset.g_dom]; exact hd
  obj {d} _ := (UP.Fits.const u (η.ob (v.pen.obj d * U))).congr
    (.of_forall fun j => congrArg η.ob ((R j).obj v d).symm)

variable {η}

omit [G.Linear KB] [G.Ab] [G.Rectangle] [G.Biexact] [G.Compatible KB] [G.ProductLength] in
lemma natural {f} (h : ∀ j, (R j).Natural η v w f) :
    (outer u η R).Natural v w f :=
  (fits u η).hom (fits u η)
    (a := fun _ d => f d * (η.ob U).id) (.of_forall h)

variable [N.Linear KB] [η.Linear KB]

omit [G.Tensor] [G.Rectangle] [G.Biexact] [G.Compatible KB] [G.ProductLength] in
lemma fine (h : ∀ j, ((R j).apply v).Fine) : ((outer u η R).g v).Fine := by
  refine ⟨(fits u η).ex ?_ (.of_forall fun j => ((h j).pushT η).ex),
    (fits u η).linear (.of_forall fun j => ((h j).pushT η).linear), ?_⟩
  · simpa only [Reset.supp, Reset.dom] using (h 0).domain
  · rw [Remote.dom, ← (R 0).dom]
    exact (h 0).nonempty

lemma owns [T.Laws] [Laws] {Y : Tests T G} (hy : Y.Valid)
    (hu : (u : Filter ℕ) ≤ atTop)
    {c : Coupon T G} (hc : c.Loose η v)
    (h : ∀ j, ((R j).apply v).Fine)
    (hp : ∀ j, (R j).Owns η Y v c (c.patchPrice η Y v j)) :
    (outer u η R).Owns Y v c (c.finalPrice η Y v) := by
  have st := hc.stage.spect (η.ob U)
  have s (j) := st.change ((h j).pushT η) ((R j).g_supp η v) ((R j).g_dom η v)
  have s' := (st.push (UP.diag u G)).change (fine u (η := η) h) rfl rfl
  have e (j) := (s j).exhibits_image (hp j).flat
  obtain ⟨_, eq, conv⟩ := Coupon.exhibits_ul s e (fun j => (R j).g_supp η v) (fits u η) s'
  refine ⟨eq.flat s', fun d hd z hz t ht => ?_⟩
  exact tendsto_nhds_unique
    ((eq.tendsto_gram s' hy conv (.of_forall fun j => (e j).fine) d r.x z).congr
      (fun j => (hp j).price d hd z hz)) (ht.mono_left hu)

end outer

namespace Portal

variable [T.Laws] [Laws] [N.Linear KB] [η.Linear KB] [η.Faithful] [η.Sym] [η.StrictMul]
variable {u η} {Y : Tests T G} {l : Filter (Remote η u T r U → Reset T r U)}

theorem rebase (hu : (u : Filter ℕ) ≤ atTop) (hy : Y.Valid) (hrank : (η.ob U).rk = 1)
    (hl : Portal η u Y l)
    (hex : ∀ j i, ∃ R : Remote η u T r U, Single η u Y (r.q j i) R) :
    ∃ f : Filter (Reset T r U), Rebase η Y r U f := by
  choose s hs using hex
  let t (p : Remote η u T r U → Reset T r U) j i := p (s j i)
  let rr p j := Reset.patch (t p j)
  let endgame p := outer u η (rr p)
  have nat {v w : Voter T N r} {f} (hv : v.Valid) (hw : w.Valid)
      (hf : (v.pen.push η).Hom (w.pen.push η) f) :
      ∀ᶠ p in l, ∀ j i, (t p j i).Natural η v w f :=
    (hl.natural hf).mono (fun _ h j i => h _ ((hs j i).natural hv hw hf))
  have ready {v : Voter T N r} (hv : v.Valid) : ∀ᶠ p in l, ∀ j, Reset.Ready η (t p j) v := by
    refine hl.simultaneous fun j => ?_
    filter_upwards [hl.fine v, hl.simultaneous
      (fun i => nat hv hv ((hv.hom j i).pushT η))] with p h h'
    exact ⟨hv, fun i => h _ ((hs j i).fine hv), fun i => h' i j i⟩
  refine ⟨l.map (fun p : Remote η u T r U → Reset T r U => p (endgame p)), hrank, hl.neBot.map _,
    fun h => eventually_map.mpr (hl.simultaneous fun i => eventually_map.mp (h i)),
    fun {v} hv => eventually_map.mpr ?_, ?_, ?_⟩
  · filter_upwards [ready hv, hl.fine v] with p h h'
    exact h' _ (outer.fine u (fun j => (h j).fine))
  · intro v w f hv hw hf
    apply eventually_map.mpr
    filter_upwards [ready hv, ready hw, nat hv hw hf.hom, hl.natural hf.hom]
      with p h k n h'
    exact h' _ (outer.natural u (fun j => (h j).natural (k j) hf (n j)))
  · intro v c hv hc
    have pieces : ∀ᶠ p in l, ∀ j i, (t p j i).Owns η Y v (c.piece η v j i)
        ((c.piece η v j i).rotatedPrice η Y v (r.q j i)) := by
      refine hl.simultaneous (fun j => hl.simultaneous fun i => ?_)
      have k := hc.loose_piece hv j i
      exact (hl.owns k).mono (fun _ h => h _ _ ((hs j i).fine hv) ((hs j i).owns hv k))
    apply eventually_map.mpr
    filter_upwards [ready hv, pieces, hl.owns (hc.loose hv)] with p h k h'
    have g := h' (endgame p) _ (outer.fine u (fun j => (h j).fine))
      (outer.owns u hy hu (hc.loose hv) (fun j => (h j).fine)
        (fun j => (h j).owns hc hy (k j)))
    exact ⟨g.flat, g.price⟩

end Portal

end OAI.NumberTheory.BSD.RADCOM.Rot
