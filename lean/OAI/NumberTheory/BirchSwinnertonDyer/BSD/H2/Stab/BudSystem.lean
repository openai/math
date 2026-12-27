module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.HEmbedding
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Extend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Stab.BudRaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Theory
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Near

/-!
# Stabilizing systems under countable parking

Complete geometry follows by a single chart for a candidate sequence.
We construct the full system and verify persistence of generic laws.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
namespace Stab
open CategoryTheory MonoidalCategory SharedCat Device

open _root_.Filter Filter Topology CAT

variable {G : Rig} {X : Raw G} {S : Allows G}
variable {A B C Z W T Z' W' : G}

namespace Bud

section Geo
variable [X.Geo]

instance : CAT0 (Bud S X A) where
  exists_strong {t} ht u v := by
    let r := binary (fun _ => mix t) (by
      intro _ _ _ _ _ _ h k
      unfold Agree at *
      rw [Raw.ten_mix_right, Raw.ten_mix_right, Raw.act_mix, h, k]) u v
    refine ⟨r.val, fun w => ?_⟩
    obtain ⟨_,_,_,_,a,b,c⟩ := u.three v w
    rw [c.dist (r.property a b), c.dist a, c.dist b, a.dist b]
    exact dist_mix_sq_le ht ..


instance [X.Conical] : IsCone (Bud S X A) where
  exists_dilations := by
    let f (t : ℝ) (u : Bud S X A) := unary (fun _ => scale t) (by
      intro Z W x y h
      unfold Agree at *
      have := congrArg (scale t) h
      simpa [← Raw.act_scale, ← Raw.ten_scale] using this) u
    exact ⟨fun t u => (f t u).val, {
      zero u := by
        obtain ⟨_,_,a⟩ := u.one
        exact ((f ..).property a).eq (zero_rep _) (scale_zero _)
      one u := by
        obtain ⟨_,_,a⟩ := u.one
        exact ((f ..).property a).eq a (scale_one _)
      ray u := by
        obtain ⟨_,_,a⟩ := u.one
        intro s t hs ht
        rw [((f s u).property a).dist ((f t u).property a), (zero_rep _).dist a]
        exact ray_scale _ hs ht
      dist_eq {t} ht u v := by
        obtain ⟨_,_,_,a,b⟩ := u.two v
        rw [((f t u).property a).dist ((f t v).property b), a.dist b]
        exact dist_scale_scale ht ..
    }⟩


lemma complete (h : Ample S X) : CompleteSpace (Bud S X A) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨Z,x,ok,r⟩ := h.joint u
  have : CauchySeq x := by
    rw [Metric.cauchySeq_iff] at *
    simp_rw [← fun m n => (r m).dist (r n)]
    exact hu
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete this
  have c : IsClosed {y : X.pt (A ⊗ Z) | Agree y y} := by
    unfold Agree
    exact isClosed_eq (by fun_prop) (by fun_prop)
  have a : Agree y y := c.mem_of_tendsto hy (Eventually.of_forall fun n => (r n).self)
  refine ⟨of ok y a, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at hy ⊢
  simpa only [fun n => (r n).dist (of_rep ok y a)] using hy

end Geo


instance [X.AllTight] : Tight (Bud S X A) where
  near u v := by
    obtain ⟨_,x,y,a,b⟩ := u.two v
    have := near x y
    rw [near_iff_tendsto_crop, tendsto_iff_dist_tendsto_zero] at this ⊢
    have e (t : ℝ) : dist (crop u t v) v = dist (crop x t y) y :=
      ((b.sup (a.shift _)).inf (a.shift _)).dist b
    simpa only [e] using this

lemma geo [X.Geo] (h : Ample S X) : (raw S X).Geo where
  complete _ := complete h
  cat A := (inferInstance : CAT0 (Bud S X A))

lemma conical [X.Geo] [X.Conical] [(raw S X).Geo] : (raw S X).Conical where
  cone A := (inferInstance : IsCone (Bud S X A))

lemma tight [X.AllTight] : (raw S X).AllTight where
  tight A := (inferInstance : Tight (Bud S X A))

lemma factor [X.Factor] : (raw S X).Factor where
  eq {A B} u u' v v' := by
    change Bud S X A at u u'
    change Bud S X B at v v'
    change (dist (u.join v) (u'.join v') ^ 2 - dist u u' ^ 2 - dist v v' ^ 2) / 2 =
      (vol u' - vol u) * (vol v' - vol v)
    obtain ⟨_,_,_,_,_,a,b,c,d⟩ := four u u' v v'
    rw [(a.join c).dist (b.join d), a.dist b, c.dist d, a.vol, b.vol, c.vol, d.vol,
      shard, shard, dist_act]
    exact Raw.Factor.eq ..


def span (S : Allows G) (X : Raw G) (Z : G) :
    SpanLaws (raw S X) (fun _ : Unit => X) where
  F _ := tensorRight Z
  r _ := 1
  pos _ := zero_lt_one
  good _ := True
  rel u a := Rep u (a ())
  sup h k := Rep.sup h k
  inf h k := Rep.inf h k
  move t := by
    intro _ _ a
    simp only [one_mul]
    exact Rep.shift a _
  act e := fun a => Rep.act a e
  blk s := fun a b => Rep.block s a b
  proj s := fun a => Rep.proj s a
  gap := by
    intro _ _ _ _ _ _ a b h
    specialize h () trivial
    rw [one_mul] at h
    exact (sub_le_sub (Rep.vol a).le (Rep.vol b).ge).trans h

lemma obeys (S : Allows G) {L : Law} (h : X.Obeys L) : (raw S X).Obeys L := by
  intro _ _ _ _ p q s u v
  obtain ⟨Z,x,y,a,b⟩ := two u v
  exact (span S X Z).holds L (fun _ _ => h) p q s ⟨fun _ => x,a⟩ ⟨fun _ => y,b⟩

end Bud

variable {P : Places}

/-- Package of countable parking hypotheses. -/
structure Room (S : Allows G) (U : System P G) : Prop where
  gen : Ample S U.gen
  loc : ∀ v, Ample S (U.loc v)

/-- The spectator extension property needed later. -/
structure Mantle (S : Allows G) (U V : System P G) where
  gen : Growth S U.gen V.gen
  loc : ∀ v, Growth S (U.loc v) (V.loc v)
  map_R (v) {A : G} (x : U.gen.pt A) : (loc v).map (U.R v x) = V.R v (gen.map x)
  law (L) : U.gen.Obeys L → V.gen.Obeys L

def Mantle.embedding {U V : System P G} (g : Mantle S U V) : U.Embedding V 1 where
  F := 𝟭 _
  cnt_obj _ := rfl
  gen := g.gen.base
  loc v := (g.loc v).base
  map_R := g.map_R

namespace Bud

def rKit (U : System P G) (v : P) (u : Bud S U.gen A) :=
  unary (fun _ => U.R v) (by
    intro _ _ _ _ h
    unfold Agree at *
    simpa only [U.R_act, U.R_ten, U.R_zero] using congrArg (U.R v) h) u

def lower (U : System P G) (v : P) (u : Bud S U.gen A) := (rKit U v u).val

lemma Rep.lower {U : System P G} {u : Bud S U.gen A} {x : U.gen.pt (A ⊗ Z)}
    (h : u.Rep x) (v : P) : (u.lower U v).Rep (U.R v x) :=
  (rKit U v u).property h

def world (S : Allows G) (U : System P G) (h : Room S U) : System P G where
  gen := raw S U.gen
  loc v := raw S (U.loc v)
  gen_geo := geo h.gen
  gen_tight := tight
  gen_cone := by
    let := geo h.gen
    exact conical
  gen_factor := factor
  loc_geo v := geo (h.loc v)
  R v := lower U v
  dist_R v {_} u w := by
    obtain ⟨_,_,_,a,b⟩ := two u w
    exact le_trans ((a.lower v).dist (b.lower v)).le ((U.dist_R ..).trans (a.dist b).ge)
  norm_R v {_} u := by
    obtain ⟨_,_,a⟩ := one u
    exact ((zero_rep _).dist (a.lower v)).trans
      ((U.norm_R ..).trans ((zero_rep _).dist a).symm)
  R_shift v {_} t u := by
    obtain ⟨_,_,a⟩ := one u
    exact ((a.shift t).lower v).eq ((a.lower v).shift t) (U.R_shift ..)
  R_act v {_ _} e u := by
    obtain ⟨_,_,a⟩ := one u
    exact ((a.act e).lower v).eq ((a.lower v).act e) (U.R_act ..)
  R_ten v {_ _} u w := by
    obtain ⟨_,_,_,a,b⟩ := two u w
    exact ((a.join b).lower v).eq ((a.lower v).join (b.lower v)) (by
      rw [shard, shard, U.R_act, U.R_ten])
  R_blk v {_ _ _} s u w := by
    obtain ⟨_,_,_,a,b⟩ := two u w
    exact ((a.block s b).lower v).eq ((a.lower v).block s (b.lower v)) (U.R_blk ..)

def mantle (S : Allows G) (U : System P G) (h : Room S U) :
    Mantle S U (world S U h) where
  gen := growth S U.gen
  loc v := growth S (U.loc v)
  map_R v {A} x := (plant_rep S _ A).eq ((plant_rep S x A).lower v) (by
    rw [U.R_ten, U.R_zero])
  law _ := obeys S

end Bud

lemma grow {U : System P G} (h : Room S U) :
    ∃ V, Nonempty (Mantle S U V) :=
  ⟨_, ⟨Bud.mantle S U h⟩⟩

/-! ### Adding heights

The existing heights themselves, on image points, form admissible
bounds: tests are untouched and tensor is literal. No new numerical
check is needed on fresh spectators.
-/

lemma Growth.map_test {Y : Raw G} (g : Growth S X Y) (m : Test A) :
    g.map (m.eval X) = m.eval Y := by
  induction m <;> simp_all [Test.eval]

structure Crown (S : Allows G) (U V : HSystem P G)
    extends Mantle S U.toSystem V.toSystem where
  h_le {A : G} (x : U.gen.pt A) : V.h (gen.map x) ≤ U.h x

def Crown.embed {U V : HSystem P G} (c : Crown S U V) : U.Embedding V 1 where
  toEmbedding := c.embedding
  h_le x := by
    rw [one_pow, Real.toNNReal_one, one_smul]
    exact c.h_le x

lemma Crown.h_map {U V : HSystem P G} (c : Crown S U V) (x : U.gen.pt A) :
    V.h (c.gen.map x) = U.h x :=
  (c.embed.h_map x).trans (by rw [one_pow, Real.toNNReal_one, one_smul])

theorem crown {U : HSystem P G} (h : Room S U.toSystem) :
    ∃ V, Nonempty (Crown S U V) := by
  obtain ⟨B,⟨g⟩⟩ := grow h
  have had : B.Admissible (fun y a => ∃ x, g.gen.map x = y ∧ U.h x ≤ ↑a) :=
    { test m := ⟨_, g.gen.map_test m, U.admissible.test m⟩
      ten := by
        rintro A C x y a b ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
        exact ⟨_, g.gen.map_ten x y, U.admissible.ten hx hy⟩
      bound := by
        rintro A x a ⟨x,rfl,hx⟩ T m
        rw [← g.gen.map_test m]
        exact (g.embedding.Q_map ..).trans_le (by
          rw [one_pow, one_mul]
          exact U.admissible.bound hx T m) }
  obtain ⟨f,max,k⟩ := had.exists_maximal
  refine ⟨⟨B,f,max⟩, ⟨⟨g,fun x => ?_⟩⟩⟩
  cases e : U.h x with
  | top => exact le_top
  | coe => exact k ⟨x,rfl,e.le⟩

end Stab
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
